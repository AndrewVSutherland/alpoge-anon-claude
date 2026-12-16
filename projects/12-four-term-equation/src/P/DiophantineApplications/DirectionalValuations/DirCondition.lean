import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace smallInProof_5

def UltrafilterTendstoTendstoCharZero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : DualNumberInProof 2 K F D) (q0 : F → F) (q : S.Dir → F → F) : Prop :=
  Loc ∧ SubMatrixRelEqCases D u ∧ (∃ t, FieldCharZeroCharZeroQuotData S t) ∧ BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0 ∧ (∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) ∧
    SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u ∧ ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u ∧ ArithmeticLevelSevenCondition S.finsuppStrictBound u

def univSup_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)

def lamIdentityBlockSize {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (τ : F) (d : S.Dir) : ℤ :=
  max (max 0 (primrecSucc (S.w d τ))) (max (primrecSucc (S.w d (τ + 1))) (-primrecSucc (S.w d τ)))

def SubringIdentityCondition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : DualNumberInProof 2 K F D) (τ : F) : Prop :=
  subringIdentity D (u 1 / u 3) ≠ 0 ∧
    S.finsuppStrictBound (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧
    S.finsuppStrictBound τ = 1 ∧ S.finsuppStrictBound (τ + 1) = 1

theorem arithmeticIdentity_40 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : ∀ i j, w (u i + u j) < Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u) (i : Fin 4) :
    w (u i) = Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hk' : Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u = w (u k) := hk
  have hle : w (u i) ≤ Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u :=
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [hk'] at hlt
  have h := hO i k
  rw [w.map_add_eq_of_lt_right hlt, hk'] at h
  exact lt_irrefl _ h

theorem arithmeticIdentity_19 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w (u ∘ σ) = Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u := by
  unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem arithmeticIdentity_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio Arithmetic.LevelSeven.pp
  rw [arithmeticIdentity_19 w u σ]
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    exact Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (u c.1 * u c.2 * subringIdentity D (u c.1 / u c.2) ^ 7) /
        Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u ^ 2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((u ∘ σ) c.1 * (u ∘ σ) c.2 *
        subringIdentity D ((u ∘ σ) c.1 / (u ∘ σ) c.2) ^ 7) / Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u ^ 2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem powIdentity_511 (a x : Γ) (ha : a ≠ 0) : (a ^ 4) ^ 2 * (x / a) ^ 7 / a = x ^ 7 := by
  rw [div_eq_iff ha, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 7 ha), ← pow_mul,
    mul_assoc, ← pow_succ', mul_comm]

theorem powLtMax {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) :
    S.finsuppStrictBound (prodMemF D S.δ0 q0 u) ^ 7 < max (maxWronskianRatio D S.finsuppStrictBound u) (univSup_12 D S.finsuppStrictBound S.δ0 u) ^ 2 := by
  obtain ⟨_, hu, _, _, _, finrankLog_3, hZImpl, hO⟩ := hS
  have hallImpl := arithmeticIdentity_40 S.finsuppStrictBound u hO
  have hnot : ∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i u) := fun i h =>
    hZImpl ⟨i, lt_of_lt_of_eq h.1 (by exact arithmeticIdentity_44 D S.finsuppStrictBound u (Equiv.swap 1 i.succ))⟩
  have h1 := finrankLog_3 (Equiv.refl _) (prodMemF D S.δ0 q0 u / u 0)
  simp only [Equiv.coe_refl, Function.comp_id] at h1
  have h2 := h1 (Or.inr ⟨hnot, Or.inl ⟨hallImpl 0, rfl⟩⟩)
  have ha : Arithmetic.FourTermSeventhPowers.maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hallImpl 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  have hprodImpl : S.finsuppStrictBound (∏ i, u i) = Arithmetic.FourTermSeventhPowers.maxCoordinateValuation S.finsuppStrictBound u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, hallImpl 0, hallImpl 1, hallImpl 2, hallImpl 3]
    simp only [pow_succ, pow_zero, one_mul]
  have hnuImpl : isUnitIffEval S.finsuppStrictBound u (prodMemF D S.δ0 q0 u / u 0) = (S.finsuppStrictBound (prodMemF D S.δ0 q0 u) ^ 7) ^ 7 := by
    unfold isUnitIffEval
    rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, hprodImpl, hallImpl 0,
      powIdentity_511 _ _ ha]
  have hR : dEqAdd D S.finsuppStrictBound S.δ0 u =
      (max (maxWronskianRatio D S.finsuppStrictBound u) (univSup_12 D S.finsuppStrictBound S.δ0 u) ^ 2) ^ 7 := by
    rw [dEqAdd, dif_neg hZImpl, ← pow_mul]
    rfl
  rw [hnuImpl, hR] at h2
  refine lt_of_not_ge fun hc => ?_
  exact absurd (pow_le_pow_left' hc 7) (not_le.mpr h2)

theorem powLeM_18 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 ≤ M) (hy : w y ^ 7 ≤ M) : w (x + y) ^ 7 ≤ M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact (pow_le_pow_left' h 7).trans hx
  · exact (pow_le_pow_left' h 7).trans hy

theorem powLtM {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 < M) (hy : w y ^ 7 < M) : w (x + y) ^ 7 < M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hx
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hy

theorem powStrictBound_63 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (k y z : F)
    (hk : w k < 1) (hy : w y ^ 7 ≤ M) (hz : w z ^ 7 ≤ M) (hM : 0 < M) :
    w (k * y * z) ^ 7 < M ^ 2 := by
  have hPowEqPowLtOne_3 : w k ^ 7 < 1 := pow_lt_one₀ zero_le hk (by norm_num)
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [map_mul, map_mul, mul_pow, mul_pow, mul_assoc]
  calc w k ^ 7 * (w y ^ 7 * w z ^ 7) ≤ w k ^ 7 * M ^ 2 := by
        rw [sq]; exact mul_le_mul' le_rfl (mul_le_mul' hy hz)
    _ < 1 * M ^ 2 := mul_lt_mul_of_pos_right hPowEqPowLtOne_3 (zero_lt_iff.mpr hM2)
    _ = M ^ 2 := one_mul _

theorem powIdentity_642 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (memComplSingletonIff : (2 : F) ≠ 0) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (g : F) (hg : w (g - 1) < 1) :
    ∃ s r : F, q g / g ^ 2 = s ^ 2 + r ∧ w s ≤ 1 ∧ w r < 1 := by
  set e := g - 1 with he
  have hgeImpl : g = 1 + e := by rw [he]; ring
  have hMem_25 : w g = 1 := by
    rw [hgeImpl, Valuation.map_add_eq_of_lt_left w (by rwa [w.map_one])]; exact w.map_one
  have hg0 : g ≠ 0 := by intro h; rw [h, w.map_zero] at hMem_25; exact zero_ne_one hMem_25
  have hValuationDistinct_13 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr memComplSingletonIff
  have hmax : max (w 1) (w e) = 1 := by rw [w.map_one]; exact max_eq_left hg.le
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, w.map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have hΔ : w (δ (1 + e) - δ 1 - δ e) ≤ w 2 := by
    have := hA.add 1 e
    rwa [hmax, Nat.cast_ofNat, mul_one] at this
  have hq1Impl : w (q 1 + (δ 1 / 2) ^ 2) ≤ w 2 := by
    have := hF.mul 1 1
    simp only [mul_one, one_mul, one_pow, w.map_one] at this
    rwa [show q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 = -(q 1 + (δ 1 / 2) ^ 2) by ring,
      Valuation.map_neg] at this
  have hqa : w (q (1 + e) - q 1 - q e - 1 * e - ((δ (1 + e) - δ 1 - δ e) / 2) ^ 2) ≤ w 2 := by
    have := hF.add 1 e
    rwa [hmax, one_pow, mul_one] at this
  have hqe : w (q e) < 1 := lt_of_le_of_lt (hF.bound e) (pow_lt_one₀ zero_le hg (by norm_num))
  set Δ := δ (1 + e) - δ 1 - δ e with hPeriodPairIdentity_2
  set s0 := (Δ + δ 1) / 2 with hs0
  have hSubNeSubNeZero : w s0 ≤ 1 := by
    have h : w (Δ + δ 1) ≤ w 2 := (w.map_add _ _).trans (max_le hΔ hd1Impl)
    have h' : s0 * 2 = Δ + δ 1 := by rw [hs0]; field_simp
    have h'' : w s0 * w 2 ≤ 1 * w 2 := by rw [← map_mul, h', one_mul]; exact h
    by_contra hc
    rw [not_le] at hc
    exact absurd h'' (not_le.mpr (mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr hValuationDistinct_13)))
  set tendstoGtAtTop := q g - s0 ^ 2 with hr0
  have hValueNonneg_54 : tendstoGtAtTop = (q (1 + e) - q 1 - q e - 1 * e - (Δ / 2) ^ 2) + (q 1 + (δ 1 / 2) ^ 2) +
      q e + e + (-(δ 1 * s0)) := by
    rw [hr0, hs0, hgeImpl]; field_simp; ring
  have hds : w (-(δ 1 * s0)) < 1 := by
    rw [Valuation.map_neg, map_mul]
    calc w (δ 1) * w s0 ≤ w 2 * 1 := mul_le_mul' hd1Impl hSubNeSubNeZero
      _ < 1 := by rwa [mul_one]
  have hIooIdentity_2 : w tendstoGtAtTop < 1 := by
    rw [hValueNonneg_54]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hds)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hqe)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt hq1Impl h2))
    exact lt_of_le_of_lt hqa h2
  refine ⟨s0 / g, tendstoGtAtTop / g ^ 2, ?_, ?_, ?_⟩
  · rw [show q g = s0 ^ 2 + tendstoGtAtTop by rw [hr0]; ring]; field_simp
  · rw [map_div₀, hMem_25, div_one]; exact hSubNeSubNeZero
  · rw [map_div₀, map_pow, hMem_25, one_pow, div_one]; exact hIooIdentity_2

theorem subringIdentityBound_30 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : SubMatrixRelEqCases D u) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (hO : ArithmeticLevelSevenCondition w u) :
    w (subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) ^ 7 ≤ maxWronskianRatio D w u ^ 2 ∧
    ∃ X : F, w (prodMemF D δ q u - X ^ 2 - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) ^ 7 <
        max (maxWronskianRatio D w u) (w X ^ 7) ^ 2 ∧
      w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7 ≤ max (maxWronskianRatio D w u) (w X ^ 7) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have memComplSingletonIff : (2 : F) ≠ 0 := two_ne_zero
  have hN : ∀ i, w (u i) = maxCoordinateValuation w u := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hle : w (u i) ≤ maxCoordinateValuation w u :=
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    have hj' : w (u i) < w (u j) := by rw [← hj]; exact hc
    have := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hj', ← hj] at this
    exact lt_irrefl _ (this.trans_le le_rfl)
  have inlInr : maxCoordinateValuation w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hpp : ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 inlInr)
  have hle : ∀ i j, w (subringIdentity D (u i / u j)) ^ 7 ≤ maxWronskianRatio D w u := by
    intro i j
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hValueNeZero_27 : 0 < maxWronskianRatio D w u := by
    obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
    have hx : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
    have ho : subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij hx
    have : w (subringIdentity D (u i / u j)) ^ 7 ≠ 0 := pow_ne_zero 7 ((Valuation.ne_zero_iff w).mpr ho)
    exact lt_of_lt_of_le (zero_lt_iff.mpr this) (hle i j)
  have hom : ∀ i, subringIdentity D (-u i / u 3) = subringIdentity D (u i / u 3) := by
    intro i
    unfold subringIdentity
    rw [neg_div, map_neg, neg_div_neg_eq]
  have hPowIdentity_11 : ∀ i, w (-u i / u 3 - 1) < 1 := by
    intro i
    have e1 : -u i / u 3 - 1 = -((u i + u 3) / u 3) := by field_simp [hu.ne 3]; ring
    rw [e1, Valuation.map_neg, map_div₀, hN 3]
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_le_mul' hc (le_refl (maxCoordinateValuation w u))
    rw [one_mul, div_mul_cancel₀ _ inlInr] at h1
    exact absurd (hO i 3) (not_lt.mpr h1)
  obtain ⟨sg, coeffIffRange, hsg, hOneLeSqrtIdentity, hPowIdentity_985⟩ := powIdentity_642 w δ q h2 memComplSingletonIff hA hF _ (hPowIdentity_11 1)
  obtain ⟨sh, comapInProof_2, hsh, hHP, hComapPowIdentity⟩ := powIdentity_642 w δ q h2 memComplSingletonIff hA hF _ (hPowIdentity_11 2)
  have permInProof_12 : prodMemF D δ q u = jjImpl D δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 +
      (sg ^ 2 + coeffIffRange) * subringIdentity D (u 2 / u 3) ^ 2 + (sh ^ 2 + comapInProof_2) * subringIdentity D (u 1 / u 3) ^ 2 +
      subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3) := by
    unfold prodMemF natDegreeIdentity
    rw [hsg, hsh, hom 1, hom 2]
  set a := subringIdentity D (u 1 / u 3) with ha
  set c := subringIdentity D (u 2 / u 3) with hc
  set n := jjImpl D δ (-u 1 / u 3) (-u 2 / u 3) with hn
  have hPowEqPowSucc_2 : w a ^ 7 ≤ maxWronskianRatio D w u := hle 1 3
  have hc7 : w c ^ 7 ≤ maxWronskianRatio D w u := hle 2 3
  refine ⟨?_, n + sg * c + sh * a, ?_⟩
  · rw [map_mul, mul_pow, sq]
    exact mul_le_mul' hPowEqPowSucc_2 hc7
  set X := n + sg * c + sh * a with hX
  set M := max (maxWronskianRatio D w u) (w X ^ 7) with hM
  have hM0Impl : 0 < M := lt_of_lt_of_le hValueNeZero_27 (le_max_left _ _)
  have haM : w a ^ 7 ≤ M := hPowEqPowSucc_2.trans (le_max_left _ _)
  have hcM : w c ^ 7 ≤ M := hc7.trans (le_max_left _ _)
  have hXLePow : w X ^ 7 ≤ M := le_max_right _ _
  have hsmImpl : ∀ s y : F, w s ≤ 1 → w y ^ 7 ≤ M → w (-(s * y)) ^ 7 ≤ M := by
    intro s y hs hy
    rw [Valuation.map_neg, map_mul]
    exact (pow_le_pow_left' (mul_le_of_le_one_left' hs) 7).trans hy
  have hNLeAdd : w n ^ 7 ≤ M := by
    have e2 : n = X + -(sg * c) + -(sh * a) := by rw [hX]; ring
    rw [e2]
    exact powLeM_18 w M _ _ (powLeM_18 w M _ _ hXLePow (hsmImpl _ _ hOneLeSqrtIdentity hcM))
      (hsmImpl _ _ hHP haM)
  refine ⟨?_, hNLeAdd⟩
  have h2s : ∀ s : F, w s ≤ 1 → w (-(2 * s)) < 1 := by
    intro s hs
    rw [Valuation.map_neg, map_mul]
    calc w 2 * w s ≤ w 2 * 1 := mul_le_mul' le_rfl hs
      _ < 1 := by rwa [mul_one]
  have hMulEqBy_281 : w (-(2 * sg * sh)) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul]
    calc w 2 * w sg * w sh ≤ w 2 * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl hOneLeSqrtIdentity) hHP
      _ < 1 := by rwa [mul_one, mul_one]
  have e3Impl : prodMemF D δ q u - X ^ 2 - a * c = coeffIffRange * c * c + comapInProof_2 * a * a + (-(2 * sg)) * n * c +
      (-(2 * sh)) * n * a + (-(2 * sg * sh)) * a * c := by
    rw [permInProof_12, hX]; ring
  rw [e3Impl]
  refine powLtM w _ _ _ ?_ (powStrictBound_63 w M _ _ _ hMulEqBy_281 haM hcM hM0Impl)
  refine powLtM w _ _ _ ?_ (powStrictBound_63 w M _ _ _ (h2s _ hHP) hNLeAdd haM hM0Impl)
  refine powLtM w _ _ _ ?_ (powStrictBound_63 w M _ _ _ (h2s _ hOneLeSqrtIdentity) hNLeAdd hcM hM0Impl)
  exact powLtM w _ _ _ (powStrictBound_63 w M _ _ _ hPowIdentity_985 hcM hcM hM0Impl)
    (powStrictBound_63 w M _ _ _ hComapPowIdentity haM haM hM0Impl)

theorem valueEqZero_964 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {p : ℕ}
    (hA : IsHomogeneousSubalgebraCondition p w δ) : δ 0 = 0 := by
  have h := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
  simpa using h

theorem mulOneOneMulLe_2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := valueEqZero_964 hA
  have h1 := hA.mul 1 1
  have h2 := hA.add 1 (-1)
  simp only [mul_one, one_mul, map_one, Valuation.map_neg, max_self, add_neg_cancel, h0,
    Nat.cast_ofNat] at h1 h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) + (δ 1 - δ 1 - δ 1) := by ring
  rw [e]
  exact Valuation.map_add_le w (by rwa [Valuation.map_neg]) h1

theorem mBound_40 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h : w (x - y) ≤ M) (hy : w y ≤ M) : w x ≤ M := by
  simpa using Valuation.map_add_le w h hy

theorem subringIdentityIdentity_138 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  simp [subringIdentity, neg_div_neg_eq]

theorem symbolEq_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  simp only [jjImpl, symbol]
  ring

theorem mulLeSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ofMulPow_2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  have hm := hA.mul g g'
  simp only [Nat.cast_ofNat] at hm
  obtain ⟨A, hAEqAdd⟩ : ∃ A, A = δ (g * g') - g * δ g' - g' * δ g := ⟨_, rfl⟩
  rw [← hAEqAdd] at hm
  have e : jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h = A * subringIdentity D h / (g * g' * 2) := by
    have hd : δ (g * g') = A + g * δ g' + g' * δ g := by rw [hAEqAdd]; ring
    simp only [jjImpl, symbol, subringIdentity, hd, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul]
  have hpos : 0 < w g * w g' * w 2 := by
    simp only [zero_lt_iff, ne_eq, mul_eq_zero, Valuation.zero_iff, not_or]
    exact ⟨⟨hg, hg'⟩, ofMulPow_2⟩
  rw [div_le_iff₀ hpos]
  calc w A * w (subringIdentity D h) ≤ w 2 * (w g * w g') * w (subringIdentity D h) := mul_le_mul_left hm _
    _ = w (subringIdentity D h) * (w g * w g' * w 2) := by ac_rfl

theorem subLeSubringIdentity_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ofMulPow_2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h) := by
  have h1 := mulLeSubringIdentity D w δ hA ofMulPow_2 (neg_ne_zero.mpr one_ne_zero) hg hh
  rw [neg_one_mul] at h1
  have h0 : w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
    have hn := mulOneOneMulLe_2 hA
    have e : jjImpl D δ (-1) h = -(δ (-1) * subringIdentity D h / 2) := by
      simp only [jjImpl, symbol, subringIdentity, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
        sub_zero]
      field_simp
    rw [e, Valuation.map_neg, map_div₀, map_mul]
    have hp : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ofMulPow_2)
    rw [div_le_iff₀ hp]
    calc w (δ (-1)) * w (subringIdentity D h) ≤ w 2 * w (subringIdentity D h) := mul_le_mul_left hn _
      _ = w (subringIdentity D h) * w 2 := mul_comm _ _
  have e2 : jjImpl D δ (-g) h - jjImpl D δ g h =
      (jjImpl D δ (-g) h - jjImpl D δ (-1) h - jjImpl D δ g h) + jjImpl D δ (-1) h := by ring
  rw [e2]
  exact Valuation.map_add_le w h1 h0

theorem subLeSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ofMulPow_2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ g (-h) - jjImpl D δ g h) ≤ w (subringIdentity D g) := by
  have e : jjImpl D δ g (-h) - jjImpl D δ g h = -(jjImpl D δ (-h) g - jjImpl D δ h g) := by
    rw [symbolEq_8 D δ g (-h), symbolEq_8 D δ g h]
    ring
  rw [e, Valuation.map_neg]
  exact subLeSubringIdentity_10 D w δ hA ofMulPow_2 hh hg

theorem subLeSubringIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ofMulPow_2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (g / g') h - (jjImpl D δ g h - jjImpl D δ g' h)) ≤ w (subringIdentity D h) := by
  have h1 := mulLeSubringIdentity D w δ hA ofMulPow_2 (div_ne_zero hg hg') hg' hh
  rw [div_mul_cancel₀ g hg'] at h1
  have e : jjImpl D δ (g / g') h - (jjImpl D δ g h - jjImpl D δ g' h) =
      -(jjImpl D δ g h - jjImpl D δ (g / g') h - jjImpl D δ g' h) := by ring
  rw [e, Valuation.map_neg]
  exact h1

theorem subLeSubringIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ofMulPow_2 : (2 : F) ≠ 0) {g h h' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    w (jjImpl D δ g (h / h') - (jjImpl D δ g h - jjImpl D δ g h')) ≤ w (subringIdentity D g) := by
  have e : jjImpl D δ g (h / h') - (jjImpl D δ g h - jjImpl D δ g h') =
      -(jjImpl D δ (h / h') g - (jjImpl D δ h g - jjImpl D δ h' g)) := by
    rw [symbolEq_8 D δ g (h / h'), symbolEq_8 D δ g h, symbolEq_8 D δ g h']
    ring
  rw [e, Valuation.map_neg]
  exact subLeSubringIdentity_3 D w δ hA ofMulPow_2 hh hh' hg

theorem mBound_46 {F : Type} [Field F] (w : Valuation F Γ) {x y z X Y Z : F} {M : Γ}
    (hx : w x = w z) (hy : w y = w z) (hz : z ≠ 0) (hk : w (y * X + x * Y) ≤ w (z * Z))
    (hX : w X ≤ M) (hZImpl : w Z ≤ M) : w Y ≤ M := by
  have hz0Impl : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact hz0Impl.ne hx
  have e : Y = ((y * X + x * Y) - y * X) / x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx0]
  rw [e, map_div₀, hx, div_le_iff₀ hz0Impl]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · refine hk.trans ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul_left hZImpl _
  · rw [map_mul, hy, mul_comm]
    exact mul_le_mul_left hX _

theorem equivSumComp_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem univSupLeMax_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : SubMatrixRelEqCases D u) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q) (hO : ArithmeticLevelSevenCondition w u) :
    univSup_12 D w δ u ≤ max (maxWronskianRatio D w u) (w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7) := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  obtain ⟨⟨-, -, dualInProof_80, -⟩, -⟩ := hL
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  have hallImpl : ∀ i, w (u i) = maxCoordinateValuation w u := by
    intro i
    have hle : w (u i) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    by_contra hne'
    have hlt : w (u i) < w (u j) := lt_of_lt_of_eq (lt_of_le_of_ne hle hne') hj
    have h := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hlt] at h
    exact (lt_irrefl _) (lt_of_lt_of_eq h hj)
  have inlInr : maxCoordinateValuation w u ≠ 0 := by
    rw [← hallImpl 0]
    exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hnA : ∀ v : Fin 4 → F, (∀ i, w (v i) = maxCoordinateValuation w u) → maxCoordinateValuation w v = maxCoordinateValuation w u := by
    intro v hvImpl
    refine le_antisymm (Finset.sup_le fun i _ => (hvImpl i).le) ?_
    rw [← hvImpl 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  have hjk : ∀ v : Fin 4 → F, (∀ i, w (v i) = maxCoordinateValuation w u) →
      matrixIdentityEqToP D w δ v = w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
    intro v hvImpl
    unfold matrixIdentityEqToP
    rw [hnA v hvImpl, map_mul, map_pow, map_prod]
    simp only [hvImpl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 inlInr)
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E, E = Finset.univ.sup fun c : Fin 4 × Fin 4 =>
      w (subringIdentity D (u c.1 / u c.2)) := ⟨_, rfl⟩
  have hE : ∀ i j, w (subringIdentity D (u i / u j)) ≤ E := fun i j => by
    rw [hBallIdentity_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
      (Finset.mem_univ (i, j))
  have hMonoIdentity_14 : E ^ 7 ≤ maxWronskianRatio D w u := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
    have hc' : E = w (subringIdentity D (u c.1 / u c.2)) := hBallIdentity_2.trans hc
    have hp : pp D w u c.1 c.2 = w (subringIdentity D (u c.1 / u c.2)) ^ 7 := by
      unfold pp
      rw [map_mul, map_mul, map_pow, hallImpl, hallImpl, ← sq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 inlInr)
    rw [hc', ← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  obtain ⟨M, hMdefImpl⟩ : ∃ M, M = max E (w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3))) := ⟨_, rfl⟩
  have hom : ∀ i j, w (subringIdentity D (u i / u j)) ≤ M := fun i j => by
    rw [hMdefImpl]
    exact le_max_of_le_left (hE i j)
  have h3 : u 3 ≠ 0 := hNeInProof 3
  have hq : ∀ i j, u i / u j ≠ 0 := fun i j => div_ne_zero (hNeInProof i) (hNeInProof j)
  have s0 : w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ M := by
    have hJImpl : w (jjImpl D δ (-(u 1 / u 3)) (-(u 2 / u 3))) ≤ M := by
      rw [hMdefImpl, ← neg_div, ← neg_div]
      exact le_max_right _ _
    have hA1 := subLeSubringIdentity_10 D w δ hA ofMulPow_2 (hq 1 3) (neg_ne_zero.mpr (hq 2 3))
    rw [subringIdentityIdentity_138, Valuation.map_sub_swap] at hA1
    have hB := mBound_40 w (hA1.trans (hom 2 3)) hJImpl
    have hA2 := subLeSubringIdentity D w δ hA ofMulPow_2 (hq 1 3) (hq 2 3)
    rw [Valuation.map_sub_swap] at hA2
    exact mBound_40 w (hA2.trans (hom 1 3)) hB
  have hk0Impl := (dualInProof_80 K F D u hu w δ q h2 hA hF (hallImpl 3)).1
  have s1 : w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ M :=
    mBound_46 w ((hallImpl 0).trans (hallImpl 3).symm) ((hallImpl 1).trans (hallImpl 3).symm) h3 hk0Impl
      s0 (hom 2 3)
  have hEquivIdentity_7 : ∀ i, w ((u ∘ Equiv.swap 1 2) i) = maxCoordinateValuation w u := fun i => hallImpl _
  have hk2Impl := (dualInProof_80 K F D (u ∘ Equiv.swap 1 2) (equivSumComp_11 hu _) w δ q h2 hA hF
    (by rw [hnA _ hEquivIdentity_7]; exact hEquivIdentity_7 3)).1
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  have e3Impl : Equiv.swap (1 : Fin 4) 2 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, e0, e1, e2, e3Impl] at hk2Impl
  have s2 : w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ M := by
    have hX : w (jjImpl D δ (u 2 / u 3) (u 1 / u 3)) ≤ M := by
      rw [symbolEq_8, Valuation.map_neg]
      exact s0
    have h' := mBound_46 w ((hallImpl 0).trans (hallImpl 3).symm) ((hallImpl 2).trans (hallImpl 3).symm)
      h3 hk2Impl hX (hom 1 3)
    rw [symbolEq_8, Valuation.map_neg]
    exact h'
  have hba : (u 1 / u 3) / (u 0 / u 3) = u 1 / u 0 := by field_simp
  have hca : (u 2 / u 3) / (u 0 / u 3) = u 2 / u 0 := by field_simp
  have s3Impl : w (jjImpl D δ (u 1 / u 0) (u 2 / u 0)) ≤ M := by
    have t1 := subLeSubringIdentity_3 D w δ hA ofMulPow_2 (hq 1 3) (hq 0 3)
      (div_ne_zero (hq 2 3) (hq 0 3))
    rw [hba, hca] at t1
    have t2 := subLeSubringIdentity_6 D w δ hA ofMulPow_2 (hq 1 3) (hq 2 3) (hq 0 3)
    rw [hca] at t2
    have t3Impl := subLeSubringIdentity_6 D w δ hA ofMulPow_2 (hq 0 3) (hq 2 3) (hq 0 3)
    rw [hca] at t3Impl
    have haaImpl : jjImpl D δ (u 0 / u 3) (u 0 / u 3) = 0 := by simp [jjImpl, symbol]
    rw [haaImpl, sub_zero] at t3Impl
    have b1Impl : w (jjImpl D δ (u 1 / u 3) (u 2 / u 0)) ≤ M :=
      mBound_40 w (t2.trans (hom 1 3)) (Valuation.map_sub_le w s0 s2)
    have b2Impl : w (jjImpl D δ (u 0 / u 3) (u 2 / u 0)) ≤ M := mBound_40 w (t3Impl.trans (hom 0 3)) s1
    exact mBound_40 w (t1.trans (hom 2 0)) (Valuation.map_sub_le w b1Impl b2Impl)
  unfold univSup_12
  refine Finset.sup_le fun k _ => ?_
  rw [hjk (u ∘ Equiv.swap 0 k) fun i => hallImpl _]
  have hb : w (jjImpl D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ M := by
    fin_cases k <;> simp [Equiv.swap_apply_def] <;> assumption
  rw [hMdefImpl] at hb
  rcases le_max_iff.mp hb with h | h
  · exact le_max_of_le_left ((pow_le_pow_left' h 7).trans hMonoIdentity_14)
  · exact le_max_of_le_right (pow_le_pow_left' h 7)

theorem jLePow_3 {F : Type} [Field F] (w : Valuation F Γ) (H X P : F) (e J n : Γ)
    (hP : w P ^ 7 ≤ e ^ 2) (hX : w (H - X ^ 2 - P) ^ 7 < max e (w X ^ 7) ^ 2)
    (hn : n ≤ max e (w X ^ 7)) (hJImpl : J ≤ max e n) (hH : w H ^ 7 < max e J ^ 2) :
    J ≤ e ∧ w H ^ 7 < e ^ 2 := by
  have hMvPolynomialEqCoeff : J ≤ e := by
    by_contra hc
    push Not at hc
    have residueEqZero_2 : e < n := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hc hJImpl) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    have hJn : J ≤ n := by rwa [max_eq_right residueEqZero_2.le] at hJImpl
    have hValueNonneg_46 : e < w X ^ 7 := by
      rcases lt_max_iff.1 (lt_of_lt_of_le residueEqZero_2 hn) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    rw [max_eq_right hValueNonneg_46.le] at hX hn
    have hsq : (w X ^ 7) ^ 2 = w (X ^ 2) ^ 7 := by
      simp only [w.map_pow, ← pow_mul]
    have hP2 : w P < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rw [← hsq]
      exact lt_of_le_of_lt hP (pow_lt_pow_left₀ hValueNonneg_46 zero_le two_ne_zero)
    have hR : w (H - X ^ 2 - P) < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rwa [← hsq]
    have finsuppSingle_53 : w (P + (H - X ^ 2 - P)) < w (X ^ 2) := w.map_add_lt hP2 hR
    have hHLeAdd : w H = w (X ^ 2) := by
      have hsplit : H = X ^ 2 + (P + (H - X ^ 2 - P)) := by ring
      rw [hsplit, w.map_add_eq_of_lt_left finsuppSingle_53]
    have hbig : max e J ^ 2 ≤ w H ^ 7 := by
      rw [max_eq_right hc.le, hHLeAdd, ← hsq]
      exact pow_le_pow_left' (hJn.trans hn) 2
    exact absurd hH (not_lt.2 hbig)
  refine ⟨hMvPolynomialEqCoeff, ?_⟩
  rwa [max_eq_left hMvPolynomialEqCoeff] at hH

theorem cIdentity_70 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ)
    (hvImpl : ∀ k, w (v k) = c) : maxCoordinateValuation w v = c := by
  apply le_antisymm
  · exact Finset.sup_le fun k _ => (hvImpl k).le
  · rw [← hvImpl 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)

theorem subringIdentityIdentity_244 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ) (hvImpl : ∀ k, w (v k) = c) (hc : c ≠ 0)
    (i j : Fin 4) : pp D w v i j = w (subringIdentity D (v i / v j)) ^ 7 := by
  unfold pp
  rw [cIdentity_70 w v c hvImpl, map_mul, map_mul, map_pow, hvImpl, hvImpl,
    show c * c * w (subringIdentity D (v i / v j)) ^ 7 = w (subringIdentity D (v i / v j)) ^ 7 * c ^ 2 by
      rw [sq, mul_comm]]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)

theorem subringIdentityIdentity_80 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  rw [h]
  field_simp
  ring

theorem mvPolynomialExistsMemEqSupEq {F : Type} [Field F] {w : Valuation F Γ} {u : Fin 4 → F}
    (hO : ArithmeticLevelSevenCondition w u) (k : Fin 4) : w (u k) = maxCoordinateValuation w u := by
  obtain ⟨mvPolynomialInProof, -, hk0Impl⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hle : w (u k) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h1 : w (u mvPolynomialInProof) = maxCoordinateValuation w u := hk0Impl.symm
  have h2 := hO mvPolynomialInProof k
  rw [Valuation.map_add_eq_of_lt_left w (h1 ▸ hlt), h1] at h2
  exact lt_irrefl _ h2

theorem subringIdentity_47 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) (X : F)
    (hX : S.finsuppStrictBound (prodMemF D S.δ0 q0 u - X ^ 2 - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) ^ 7 <
      max (maxWronskianRatio D S.finsuppStrictBound u) (S.finsuppStrictBound X ^ 7) ^ 2)
    (hH : S.finsuppStrictBound (prodMemF D S.δ0 q0 u) ^ 7 < maxWronskianRatio D S.finsuppStrictBound u ^ 2) :
    SubringIdentityCondition u S (X / subringIdentity D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, hZImpl, hO⟩ := hS
  have hN : ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := mvPolynomialExistsMemEqSupEq hO
  have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero S.finsuppStrictBound).2 (hu.ne 0)
  have hpp : ∀ i j, pp D S.finsuppStrictBound u i j = S.finsuppStrictBound (subringIdentity D (u i / u j)) ^ 7 :=
    subringIdentityIdentity_244 D S.finsuppStrictBound u _ hN inlInr
  have hDir_19 : ∀ (t : Fin 3) i j,
      pp D S.finsuppStrictBound (toFunInvFun t u) i j = S.finsuppStrictBound (subringIdentity D (toFunInvFun t u i / toFunInvFun t u j)) ^ 7 :=
    fun t => subringIdentityIdentity_244 D S.finsuppStrictBound (toFunInvFun t u) _ (fun k => hN _) inlInr
  have hx : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hu.ne k) (hu.ne 3)
  have hdiff : ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i / u 3) - subringIdentity D (u j / u 3) := by
    intro i j
    rw [← subringIdentityIdentity_80 D (hx i) (hx j)]
    congr 1
    field_simp [hu.ne i, hu.ne j, hu.ne 3]
  have famCondition_2 : subringIdentity D (u 3 / u 3) = 0 := by
    rw [div_self (hu.ne 3)]
    simp [subringIdentity]
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (S.finsuppStrictBound (subringIdentity D (u 0 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))))
      (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) := ⟨_, rfl⟩
  have haM : ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k <;> simp [hM, famCondition_2]
  have hom : ∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ M := fun i j => by
    rw [hdiff]
    exact (S.finsuppStrictBound.map_sub _ _).trans (max_le (haM i) (haM j))
  have hPowEqBy_491 : maxWronskianRatio D S.finsuppStrictBound u ≤ M ^ 7 := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.sup_le fun c _ => by
      rw [hpp]
      exact pow_le_pow_left₀ zero_le (hom _ _) 7
  have hSubringIdentityIdentity_51 : ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) ^ 7 ≤ maxWronskianRatio D S.finsuppStrictBound u := fun k => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ (k, 3))
  have hMk : ∃ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) = M := by
    rcases le_total (max (S.finsuppStrictBound (subringIdentity D (u 0 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))))
      (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) with h | h
    · exact ⟨2, by rw [hM, max_eq_right h]⟩
    · rcases le_total (S.finsuppStrictBound (subringIdentity D (u 0 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) with h' | h'
      · exact ⟨1, by rw [hM, max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [hM, max_eq_left h, max_eq_left h']⟩
  have hPowEqBy_522 : M ^ 7 ≤ maxWronskianRatio D S.finsuppStrictBound u := by
    obtain ⟨k, hk⟩ := hMk
    rw [← hk]
    exact hSubringIdentityIdentity_51 k
  have hM0Impl : M ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
    intro h0
    have h1 := hom i j
    rw [h0] at h1
    have h2 := (map_eq_zero S.finsuppStrictBound).1 (le_antisymm h1 zero_le)
    exact div_ne_zero hij (div_ne_zero (hu.ne i) (hu.ne j)) h2
  have hMaxEqLeMaxRight_2 : 0 < M := zero_lt_iff.2 hM0Impl
  have hsum : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    field_simp [hu.ne 3]
    linear_combination h
  have hDs : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    rw [← map_add, ← map_add, hsum]
    simp
  have hR : subringIdentity D (u 0 / u 3) + subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3) =
      subringIdentity D (u 0 / u 3) * (u 0 / u 3 + 1) + subringIdentity D (u 1 / u 3) * (u 1 / u 3 + 1) +
        subringIdentity D (u 2 / u 3) * (u 2 / u 3 + 1) := by
    have e : ∀ k, subringIdentity D (u k / u 3) * (u k / u 3) = D (u k / u 3) :=
      fun k => div_mul_cancel₀ _ (hx k)
    linear_combination -(e 0) - e 1 - e 2 - hDs
  have hη : ∀ k, S.finsuppStrictBound (u k / u 3 + 1) < 1 := fun k => by
    rw [show u k / u 3 + 1 = (u k + u 3) / u 3 by field_simp [hu.ne 3], map_div₀, hN 3]
    exact (div_lt_one₀ (zero_lt_iff.2 inlInr)).2 (hO k 3)
  have htermImpl : ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3) * (u k / u 3 + 1)) < M := fun k => by
    rw [map_mul]
    calc _ ≤ M * S.finsuppStrictBound (u k / u 3 + 1) := by gcongr; exact haM k
      _ < M * 1 := mul_lt_mul_of_pos_left (hη     k) hMaxEqLeMaxRight_2
      _ = M := mul_one M
  have primeCondition_23 : S.finsuppStrictBound (subringIdentity D (u 0 / u 3) + subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3)) < M := by
    rw [hR]
    exact S.finsuppStrictBound.map_add_lt (S.finsuppStrictBound.map_add_lt (htermImpl 0) (htermImpl 1)) (htermImpl 2)
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have h := S.small
    simpa using h
  have hMBound_9 : ∀ y, S.finsuppStrictBound y ≤ M → S.finsuppStrictBound (2 * y) < M := fun y hy => by
    rw [map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound y ≤ S.finsuppStrictBound 2 * M := by gcongr
      _ < 1 * M := mul_lt_mul_of_pos_right h2               hMaxEqLeMaxRight_2
      _ = M := one_mul M
  have hz : ∀ t, maxWronskianRatio D S.finsuppStrictBound u ≤ pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun t u) := fun t => not_lt.1 fun h => hZImpl ⟨t, h⟩
  have key : ∀ y z : F, S.finsuppStrictBound y < M → S.finsuppStrictBound z < M →
      ¬ maxWronskianRatio D S.finsuppStrictBound u ≤ max (S.finsuppStrictBound y ^ 7) (S.finsuppStrictBound z ^ 7) := by
    intro y z hy hz' h
    have h7 := h.trans_lt (max_lt (pow_lt_pow_left₀ hy zero_le (by norm_num))
      (pow_lt_pow_left₀ hz' zero_le (by norm_num)))
    exact lt_irrefl _ (hPowEqBy_522.trans_lt h7)
  have n0 : pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun 0 u) =
      max (S.finsuppStrictBound (subringIdentity D (u 0 / u 1)) ^ 7) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) ^ 7) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hDir_19, hDir_19]
    rfl
  have n1 : pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun 1 u) =
      max (S.finsuppStrictBound (subringIdentity D (u 0 / u 2)) ^ 7) (S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hDir_19, hDir_19]
    rfl
  have n2Impl : pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun 2 u) =
      max (S.finsuppStrictBound (subringIdentity D (u 0 / u 3)) ^ 7) (S.finsuppStrictBound (subringIdentity D (u 2 / u 1)) ^ 7) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [hDir_19, hDir_19]
    rfl
  have hc' : S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = M := by
    by_contra hNeInProof
    have hlt := lt_of_le_of_ne (haM 2) hNeInProof
    refine key (subringIdentity D (u 0 / u 1)) (subringIdentity D (u 2 / u 3)) ?_ hlt (n0 ▸ hz 0)
    rw [show subringIdentity D (u 0 / u 1) = (subringIdentity D (u 0 / u 3) + subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3)) -
      2 * subringIdentity D (u 1 / u 3) - subringIdentity D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt primeCondition_23 (hMBound_9 _ (haM 1))) hlt
  have ha' : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) = M := by
    by_contra hNeInProof
    have hlt := lt_of_le_of_ne (haM 1) hNeInProof
    refine key (subringIdentity D (u 0 / u 2)) (subringIdentity D (u 1 / u 3)) ?_ hlt (n1 ▸ hz 1)
    rw [show subringIdentity D (u 0 / u 2) = (subringIdentity D (u 0 / u 3) + subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3)) -
      subringIdentity D (u 1 / u 3) - 2 * subringIdentity D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt primeCondition_23 hlt) (hMBound_9 _ (haM 2))
  have ha0 : S.finsuppStrictBound (subringIdentity D (u 0 / u 3)) = M := by
    by_contra hNeInProof
    have hlt := lt_of_le_of_ne (haM 0) hNeInProof
    refine key (subringIdentity D (u 0 / u 3)) (subringIdentity D (u 2 / u 1)) hlt ?_ (n2Impl ▸ hz 2)
    rw [show subringIdentity D (u 2 / u 1) = (subringIdentity D (u 0 / u 3) + subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3)) -
      subringIdentity D (u 0 / u 3) - 2 * subringIdentity D (u 1 / u 3) by rw [hdiff]; ring]
    exact S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt primeCondition_23 hlt) (hMBound_9 _ (haM 1))
  have hac : S.finsuppStrictBound (subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3)) = M := by
    rw [show subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3) = -subringIdentity D (u 0 / u 3) +
      (subringIdentity D (u 0 / u 3) + subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3)) by ring,
      S.finsuppStrictBound.map_add_eq_of_lt_left, S.finsuppStrictBound.map_neg, ha0]
    rw [S.finsuppStrictBound.map_neg, ha0]
    exact primeCondition_23
  have hP : S.finsuppStrictBound (subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) = M ^ 2 := by
    rw [map_mul, ha', hc', sq]
  have hPowEqPowLtOne_2 : S.finsuppStrictBound X ^ 7 ≤ maxWronskianRatio D S.finsuppStrictBound u := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le, show (S.finsuppStrictBound X ^ 7) ^ 2 = (S.finsuppStrictBound X ^ 2) ^ 7 by
      rw [← pow_mul, ← pow_mul]] at hX
    have hE := lt_of_pow_lt_pow_left₀ 7 zero_le hX
    have hHImpl : S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < S.finsuppStrictBound X ^ 2 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans ?_)
      rw [show (S.finsuppStrictBound X ^ 2) ^ 7 = (S.finsuppStrictBound X ^ 7) ^ 2 by rw [← pow_mul, ← pow_mul]]
      exact pow_lt_pow_left₀ hgt zero_le two_ne_zero
    have hP' : S.finsuppStrictBound (subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) < S.finsuppStrictBound X ^ 2 := by
      rw [hP]
      exact pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 7 zero_le (hPowEqBy_522.trans_lt hgt)) zero_le
        two_ne_zero
    have h3 : S.finsuppStrictBound (X ^ 2) < S.finsuppStrictBound X ^ 2 := by
      rw [show X ^ 2 = prodMemF D S.δ0 q0 u - (prodMemF D S.δ0 q0 u - X ^ 2 -
        subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3) by ring]
      exact S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hHImpl hE) hP'
    rw [map_pow] at h3
    exact lt_irrefl _ h3
  have hmax : max (maxWronskianRatio D S.finsuppStrictBound u) (S.finsuppStrictBound X ^ 7) ≤ M ^ 7 := max_le hPowEqBy_491 (hPowEqPowLtOne_2.trans hPowEqBy_491)
  have hPowEqPowMul_18 : (M ^ 7) ^ 2 = (M ^ 2) ^ 7 := by rw [← pow_mul, ← pow_mul]
  have hE : S.finsuppStrictBound (prodMemF D S.δ0 q0 u - X ^ 2 - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hX.trans_le ?_)
    rw [← hPowEqPowMul_18]
    exact pow_le_pow_left₀ zero_le hmax 2
  have hH2 : S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans_le ?_)
    rw [← hPowEqPowMul_18]
    exact pow_le_pow_left₀ zero_le hPowEqBy_491 2
  have hY : S.finsuppStrictBound (X ^ 2 - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) < M ^ 2 := by
    rw [show X ^ 2 - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3) = prodMemF D S.δ0 q0 u -
      (prodMemF D S.δ0 q0 u - X ^ 2 - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) -
      2 * (subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) by ring]
    refine S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hH2 hE) ?_
    rw [map_mul, hP]
    exact mul_lt_of_lt_one_left (pow_pos hMaxEqLeMaxRight_2 2) h2
  have hX2 : S.finsuppStrictBound X ^ 2 = M ^ 2 := by
    rw [← map_pow, ← hP]
    exact S.finsuppStrictBound.map_eq_of_sub_lt (by rw [hP]; exact hY)
  have hValuationIdentity_7 : S.finsuppStrictBound X = M :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.ge)
  have ha1Impl : subringIdentity D (u 1 / u 3) ≠ 0 := fun h => hM0Impl (by rw [← ha', h, map_zero])
  have hτ : S.finsuppStrictBound (X / subringIdentity D (u 1 / u 3)) = 1 := by
    rw [map_div₀, hValuationIdentity_7, ha', div_self hM0Impl]
  refine ⟨ha1Impl, ?_, hτ, ?_⟩
  · rw [show subringIdentity D (u 2 / u 3) - (X / subringIdentity D (u 1 / u 3)) ^ 2 * subringIdentity D (u 1 / u 3) =
      -(X ^ 2 - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) / subringIdentity D (u 1 / u 3) by
        field_simp
        ring, map_div₀, Valuation.map_neg, ha']
    exact (div_lt_iff₀ hMaxEqLeMaxRight_2).2 (by rw [← sq]; exact hY)
  · have e : (X / subringIdentity D (u 1 / u 3) + 1) ^ 2 =
        (subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3)) / subringIdentity D (u 1 / u 3) +
          ((X ^ 2 - subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3)) / subringIdentity D (u 1 / u 3) ^ 2 +
            2 * (X / subringIdentity D (u 1 / u 3))) := by
      field_simp
      ring
    have h1 : S.finsuppStrictBound ((subringIdentity D (u 1 / u 3) + subringIdentity D (u 2 / u 3)) / subringIdentity D (u 1 / u 3)) = 1 := by
      rw [map_div₀, hac, ha', div_self hM0Impl]
    have hsq : S.finsuppStrictBound ((X / subringIdentity D (u 1 / u 3) + 1) ^ 2) = 1 := by
      rw [e, S.finsuppStrictBound.map_add_eq_of_lt_left, h1]
      rw [h1]
      refine S.finsuppStrictBound.map_add_lt ?_ ?_
      · rw [map_div₀, map_pow, ha']
        exact (div_lt_one₀ (pow_pos hMaxEqLeMaxRight_2 2)).2 hY
      · rw [map_mul, hτ, mul_one]
        exact h2
    rw [map_pow] at hsq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))

theorem multiplicativeIdentity_41 {a : Γ} (ha : a ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ, a = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧
      logLeNatAbs a = r ∧ primrecSucc a = -n := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  refine ⟨(ofLex (Multiplicative.toAdd b)).1, (ofLex (Multiplicative.toAdd b)).2, ?_, ?_, ?_⟩
  · rfl
  · simp [logLeNatAbs, ha]
  · simp [primrecSucc, ha]

theorem multiplicativeIff_5 (r s : ℝ) (n m : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ n < m := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem multiplicativeIdentity_46 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem primrecSuccEqZero_31 : primrecSucc (1 : Γ) = 0 := by
  have h1 := multiplicativeIdentity_46
  rw [h1]; simp [primrecSucc]

theorem primrecSuccIdentity_187 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨r, n, rfl, -, hn⟩ := multiplicativeIdentity_41 ha
  obtain ⟨s, m, rfl, -, hm⟩ := multiplicativeIdentity_41 hb
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add]
  have h : ((Multiplicative.ofAdd (toLex (r, n) + toLex (s, m)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≠ 0 :=
    WithZero.coe_ne_zero
  simp only [primrecSucc, h, dite_false, WithZero.unzero_coe, toAdd_ofAdd]
  show -(n + m) = -n + -m
  ring

theorem primrecSuccIdentity_209 {a : Γ} (ha : a ≠ 0) (k : ℕ) : primrecSucc (a ^ k) = k * primrecSucc a := by
  induction k with
  | zero => rw [pow_zero, primrecSuccEqZero_31]; simp
  | succ k ih =>
    rw [pow_succ, primrecSuccIdentity_187 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem primrecSuccEqMin_2 (x : Γ) (hx : logLeNatAbs x = 0) : primrecSucc (max 1 x) = min 0 (primrecSucc x) := by
  by_cases h0 : x = 0
  · subst h0; rw [max_eq_left zero_le, primrecSuccEqZero_31]; simp [primrecSucc]
  obtain ⟨r, n, rfl, hr, hn⟩ := multiplicativeIdentity_41 h0
  have hr0 : r = 0 := by rw [← hr, hx]
  subst hr0
  have h1 := multiplicativeIdentity_46
  rw [hn]
  rcases le_or_gt n 0 with hn0Impl | hn0Impl
  · have : ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤ 1 := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, hn0Impl⟩
    rw [max_eq_left this, primrecSuccEqZero_31]; omega
  · have : (1 : Γ) ≤
        ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, hn0Impl.le⟩
    rw [max_eq_right this, ← hn]; omega

theorem multiplicativeIffLt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha0 : primrecSucc a = 0) (hb0Impl : primrecSucc b = 0)
    (h : a < b) : logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := multiplicativeIdentity_41 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := multiplicativeIdentity_41 hb
  rw [multiplicativeIff_5] at h
  rw [hr, hs]
  rcases h with h | ⟨-, h⟩
  · exact h
  · omega

theorem aLtB_4 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := multiplicativeIdentity_41 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := multiplicativeIdentity_41 hb
  rw [multiplicativeIff_5]; left; rwa [← hr, ← hs]

theorem valueEqZero_931 : logLeNatAbs (1 : Γ) = 0 := by
  have h1 := multiplicativeIdentity_46
  rw [h1]; simp [logLeNatAbs]

theorem subringIdentityIdentity_243 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subEqZeroMapZeroEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DualNumberInProof p K F D) (d : S.Dir) {x y : F} (h : S.finsuppStrictBound (x - y) < S.finsuppStrictBound y) :
    S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hy : y ≠ 0 := by
    intro hy; rw [hy, map_zero] at h; exact absurd h (not_lt.mpr zero_le)
  have h1 := multiplicativeIffLt ((S.finsuppStrictBound.ne_zero_iff).mpr hxy) ((S.finsuppStrictBound.ne_zero_iff).mpr hy)
    (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _) h
  rw [← S.size d (x - y), ← S.size d y] at h1
  have h2 := aLtB_4 (((S.w d).ne_zero_iff).mpr hxy) (((S.w d).ne_zero_iff).mpr hy) h1
  have : x = y + (x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ h2]

theorem mulStrictBound_14 {F : Type} [Field F] (v : Valuation F Γ) {s x : F} {N α : Γ}
    (hs : v s < N) (hx : v x ≤ α) (hα : α ≠ 0) : v (s * x) < N * α := by
  rw [map_mul]
  calc v s * v x ≤ v s * α := mul_le_mul_right hx _
    _ < N * α := (mul_lt_mul_iff_left₀ (zero_lt_iff.mpr hα)).mpr hs

theorem primrecSuccIdentity_29 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ) (d : S.Dir) :
    primrecSucc (maxWronskianRatio D (S.w d) u) = 7 * (primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) + 2 * min 0 (primrecSucc (S.w d τ))) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨hA0Impl, hCA, hτ1, hDir_48⟩ := hτ
  have hNeInProof := hu.ne
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hN : ∀ j, S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro j
    apply le_antisymm (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ j))
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u k) := hk
    by_contra hlt
    rw [not_le, hk] at hlt
    have := hO k j
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hk'] at this
    exact lt_irrefl _ this
  have hU : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    rw [← Valuation.map_neg (S.w d) (u 3)]
    apply subEqZeroMapZeroEq
    rw [Valuation.map_neg, sub_neg_eq_add, hN 3]
    exact hO i 3
  have hNdImpl : maxCoordinateValuation (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hU i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hNeInProof 3)
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = fun i => subringIdentity D (u i) := ⟨_, rfl⟩
  have hom : ∀ i j, subringIdentity D (u i / u j) = E i - E j := fun i j => by
    rw [hE]; exact subringIdentityIdentity_243 D (hNeInProof i) (hNeInProof j)
  have he : ∀ i, u i * E i = D (u i) := fun i => by
    rw [hE]; simp only [subringIdentity]; field_simp [hNeInProof i]
  rw [hom] at hA0Impl hCA
  rw [hom] at hCA
  rw [hom]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hsum; simpa [map_add] using this
  have hrel : u 0 * (E 0 - E 3) + u 1 * (E 1 - E 3) + u 2 * (E 2 - E 3) = 0 := by
    linear_combination he 0 + he 1 + he 2 + he 3 + hD - E 3 * hsum
  set A := E 1 - E 3 with hAEqAdd
  set B := E 0 - E 3 with hBdefImpl
  set C := E 2 - E 3 with hCdef
  set α := S.finsuppStrictBound A with hα
  have hα0 : α ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr hA0Impl
  have hZeroLtIffIdentity_5 : (0 : Γ) < α := zero_lt_iff.mpr hα0
  have reflInProof_9 : S.finsuppStrictBound (u 3) ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr (hNeInProof 3)
  have hQ : S.finsuppStrictBound (τ ^ 2 * A) = α := by rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hP : S.finsuppStrictBound ((τ + 1) ^ 2 * A) = α := by rw [map_mul, map_pow, hDir_48, one_pow, one_mul]
  have hMulEqMapMul : S.finsuppStrictBound (τ * A) = α := by rw [map_mul, hτ1, one_mul]
  have hC : S.finsuppStrictBound C = α := by
    rw [← hQ]; apply Valuation.map_eq_of_sub_lt; rw [hQ]; exact hCA
  have hB : S.finsuppStrictBound B ≤ α := by
    have e1 : u 0 * B = -(u 1 * A + u 2 * C) := by linear_combination hrel
    have e2 : S.finsuppStrictBound (u 0 * B) ≤ S.finsuppStrictBound (u 3) * α := by
      rw [e1, Valuation.map_neg]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hN 1, hN 3]
      · rw [map_mul, hN 2, hN 3, hC]
    rw [map_mul, hN 0, ← hN 3] at e2
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr reflInProof_9)).mp e2
  have hMulMemLattice : ∀ x : F, S.finsuppStrictBound x ≤ α → S.finsuppStrictBound (2 * x) < α := fun x hx => by
    rw [map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound x ≤ S.finsuppStrictBound 2 * α := mul_le_mul_right hx _
      _ < α := mul_lt_of_lt_one_left hZeroLtIffIdentity_5 h2
  have hsmImpl : ∀ i x, S.finsuppStrictBound x ≤ α → S.finsuppStrictBound ((u i + u 3) * x) < S.finsuppStrictBound (u 3) * α := fun i x hx =>
    mulStrictBound_14 _ (by rw [hN 3]; exact hO i 3) hx hα0
  have hAddEqBy_130 : S.finsuppStrictBound (B + A + C) < α := by
    have e1 : u 3 * (B + A + C) = (u 0 + u 3) * B + (u 1 + u 3) * A + (u 2 + u 3) * C := by
      linear_combination -hrel
    have e2 : S.finsuppStrictBound (u 3 * (B + A + C)) < S.finsuppStrictBound (u 3) * α := by
      rw [e1]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hsmImpl 0 B hB) (hsmImpl 1 A le_rfl))
        (hsmImpl 2 C hC.le)
    rw [map_mul] at e2
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr reflInProof_9)).mp e2
  have submoduleMembership_4 : S.w d C = S.w d (τ ^ 2 * A) := by
    apply subEqZeroMapZeroEq; rw [hQ]; exact hCA
  have tB : S.w d B = S.w d ((τ + 1) ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) B]
    apply subEqZeroMapZeroEq
    rw [hP, show -B - (τ + 1) ^ 2 * A = -(B + A + C) + (C - τ ^ 2 * A) + -(2 * (τ * A)) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hCA) ?_
    · rw [Valuation.map_neg]; exact hAddEqBy_130
    · rw [Valuation.map_neg]; exact hMulMemLattice _ hMulEqMapMul.le
  have hSubEqPow_2 : S.w d (A - C) = S.w d ((τ + 1) ^ 2 * A) := by
    apply subEqZeroMapZeroEq
    rw [hP, show A - C - (τ + 1) ^ 2 * A = -(C - τ ^ 2 * A) + -(2 * (τ * A)) + -(2 * (τ ^ 2 * A))
      by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_neg]; exact hCA
    · rw [Valuation.map_neg]; exact hMulMemLattice _ hMulEqMapMul.le
    · rw [Valuation.map_neg]; exact hMulMemLattice _ hQ.le
  have hSubEqPow : S.w d (B - A) = S.w d (τ ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) (B - A)]
    apply subEqZeroMapZeroEq
    rw [hQ, show -(B - A) - τ ^ 2 * A = -(B + A + C) + 2 * A + (C - τ ^ 2 * A) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (hMulMemLattice _ le_rfl)) hCA
    rw [Valuation.map_neg]; exact hAddEqBy_130
  have hSubIdentity_42 : S.w d (B - C) = S.w d A := by
    rw [← Valuation.map_neg (S.w d) (B - C)]
    apply subEqZeroMapZeroEq
    rw [show -(B - C) - A = -(B + A + C) + 2 * C by ring]
    refine Valuation.map_add_lt _ ?_ (hMulMemLattice _ hC.le)
    rw [Valuation.map_neg]; exact hAddEqBy_130
  set M := max 1 (S.w d τ) with hM
  set T := M ^ 2 * S.w d A with hT
  have hM1 : 1 ≤ M := le_max_left _ _
  have bAImpl : S.w d A ≤ T := by
    calc S.w d A = 1 * S.w d A := (one_mul _).symm
      _ ≤ T := mul_le_mul_left (one_le_pow_of_one_le' hM1 2) _
  have bQ : S.w d (τ ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    exact mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) 2) _
  have matrixInProof_86 : S.w d ((τ + 1) ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_max_right _ _) ?_)
    rw [map_one]; exact le_max_left _ _

  have hLtInProof_14 : S.w d (E 0 - E 1) ≤ T := by
    rw [show E 0 - E 1 = B - A by rw [hBdefImpl, hAEqAdd]; ring, hSubEqPow]; exact bQ
  have hLinearCombinationIdentity_2 : S.w d (E 0 - E 2) ≤ T := by
    rw [show E 0 - E 2 = B - C by rw [hBdefImpl, hCdef]; ring, hSubIdentity_42]; exact bAImpl
  have hLinearCombinationIdentity : S.w d (E 0 - E 3) ≤ T := tB.le.trans matrixInProof_86
  have hAddCommIdentity : S.w d (E 1 - E 2) ≤ T := by
    rw [show E 1 - E 2 = A - C by rw [hAEqAdd, hCdef]; ring, hSubEqPow_2]; exact matrixInProof_86
  have hAddCommIdentity_2 : S.w d (E 1 - E 3) ≤ T := bAImpl
  have hProdsEqCardImageLe : S.w d (E 2 - E 3) ≤ T := submoduleMembership_4.le.trans bQ
  have valuePosOneNeZero : S.w d (E 1 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hLtInProof_14
  have hValuationBoundEqCardImageLe : S.w d (E 2 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hLinearCombinationIdentity_2
  have hSubEqValuation_3 : S.w d (E 3 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact hLinearCombinationIdentity
  have hCardEqCardImageLe_4 : S.w d (E 2 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact hAddCommIdentity
  have hSubEqValuation_2 : S.w d (E 3 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact hAddCommIdentity_2
  have hIsCoprimeEqPowRight : S.w d (E 3 - E 2) ≤ T := by rw [Valuation.map_sub_swap]; exact hProdsEqCardImageLe
  have hV : ∀ i j, S.w d (E i - E j) ≤ T := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (rw [sub_self, map_zero]; exact zero_le)
      | exact hLtInProof_14 | exact hLinearCombinationIdentity_2 | exact hLinearCombinationIdentity | exact valuePosOneNeZero | exact hAddCommIdentity | exact hAddCommIdentity_2
      | exact hValuationBoundEqCardImageLe | exact hCardEqCardImageLe_4 | exact hProdsEqCardImageLe | exact hSubEqValuation_3 | exact hSubEqValuation_2 | exact hIsCoprimeEqPowRight
  have hpp : ∀ i j, pp D (S.w d) u i j = S.w d (E i - E j) ^ 7 := by
    intro i j
    show S.w d (u i * u j * subringIdentity D (u i / u j) ^ 7) / maxCoordinateValuation (S.w d) u ^ 2 = _
    rw [map_mul, map_mul, map_pow, hU i, hU j, hNdImpl, hom, pow_two]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hu3 hu3)
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u = T ^ 7 := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by rw [hpp]; exact pow_le_pow_left' (hV c.1 c.2) 7
    · rcases le_total (S.w d τ) 1 with h | h
      · have hTe : T = S.w d (E 1 - E 3) := by
          show M ^ 2 * S.w d A = S.w d A
          rw [show M = 1 from max_eq_left h, one_pow, one_mul]
        rw [hTe, ← hpp 1 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (1, 3))
      · have hTe : T = S.w d (E 2 - E 3) := by
          show M ^ 2 * S.w d A = S.w d C
          rw [show M = S.w d τ from max_eq_right h, submoduleMembership_4, map_mul, map_pow]
        rw [hTe, ← hpp 2 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (2, 3))
  have hM0Impl : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have hNeZeroIffDistinct_5 : S.w d A ≠ 0 := ((S.w d).ne_zero_iff).mpr hA0Impl
  have hT0Impl : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 hM0Impl) hNeZeroIffDistinct_5
  have hlg : logLeNatAbs (S.w d τ) = 0 := by rw [S.size d τ, hτ1, valueEqZero_931]
  rw [hep, primrecSuccIdentity_209 hT0Impl 7, hT, primrecSuccIdentity_187 (pow_ne_zero 2 hM0Impl) hNeZeroIffDistinct_5,
    primrecSuccIdentity_209 hM0Impl 2, hM, primrecSuccEqMin_2 _ hlg]
  push_cast
  ring

theorem multiplicativeIdentity_4 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem multiplicativeEqR_8 (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [logLeNatAbs]

theorem primrecSuccIdentity_164 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [primrecSucc]

theorem multiplicativeIdentity_45 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem primrecSuccIdentity_17 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : primrecSucc (γ * η) = primrecSucc γ + primrecSucc η := by
  obtain ⟨r, n, rfl⟩ := multiplicativeIdentity_4 hγ
  obtain ⟨r', n', rfl⟩ := multiplicativeIdentity_4 hη
  rw [multiplicativeIdentity_45, primrecSuccIdentity_164, primrecSuccIdentity_164, primrecSuccIdentity_164]
  ring

theorem mulEqAdd_147 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : logLeNatAbs (γ * η) = logLeNatAbs γ + logLeNatAbs η := by
  obtain ⟨r, n, rfl⟩ := multiplicativeIdentity_4 hγ
  obtain ⟨r', n', rfl⟩ := multiplicativeIdentity_4 hη
  rw [multiplicativeIdentity_45, multiplicativeEqR_8, multiplicativeEqR_8, multiplicativeEqR_8]

theorem primrecSuccIff_67 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : logLeNatAbs γ = logLeNatAbs η) :
    γ ≤ η ↔ primrecSucc η ≤ primrecSucc γ := by
  obtain ⟨r, n, rfl⟩ := multiplicativeIdentity_4 hγ
  obtain ⟨r', n', rfl⟩ := multiplicativeIdentity_4 hη
  rw [multiplicativeEqR_8, multiplicativeEqR_8] at h
  subst h
  rw [primrecSuccIdentity_164, primrecSuccIdentity_164, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem eqOrNePosIffNeZeroLt {γ η : Γ} (hη : η ≠ 0) (h : logLeNatAbs γ < logLeNatAbs η) : γ < η := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact pos_iff_ne_zero.2 hη
  obtain ⟨r, n, rfl⟩ := multiplicativeIdentity_4 hγ
  obtain ⟨r', n', rfl⟩ := multiplicativeIdentity_4 hη
  rw [multiplicativeEqR_8, multiplicativeEqR_8] at h
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem primrecSuccIdentity_117 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  have h : (1 : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, multiplicativeEqR_8, primrecSuccIdentity_164]
  simp

theorem absurdNotLeLe_3 {γ η : Γ} (hγ : γ ≠ 0) (h : γ ≤ η) : logLeNatAbs γ ≤ logLeNatAbs η := by
  by_contra hlt
  exact absurd h (not_le.mpr (eqOrNePosIffNeZeroLt hγ (lt_of_not_ge hlt)))

theorem invNeZeroMulInvCancelEq_4 {γ : Γ} (h : γ ≠ 0) : logLeNatAbs γ⁻¹ = -logLeNatAbs γ := by
  have e := mulEqAdd_147 h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, primrecSuccIdentity_117.1] at e
  linarith

theorem primrecSuccIdentity_142 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  induction n with
  | zero => simp [primrecSuccIdentity_117.2]
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_17 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem maxIdentity_78 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (max a b) = max (logLeNatAbs a) (logLeNatAbs b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (absurdNotLeLe_3 ha h)]
  · rw [max_eq_left h, max_eq_left (absurdNotLeLe_3 hb h)]


def DirCondition (a b : Γ) : Prop := (a = 0 ↔ b = 0) ∧ logLeNatAbs a = logLeNatAbs b

theorem h0H1 {a a' b b' : Γ} (ha : DirCondition a a')
    (hb : DirCondition b b') : DirCondition (a * b) (a' * b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [DirCondition, h0, e]
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    simp [DirCondition, h1, e]
  have h0Impl : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h1Impl : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨by simp [h0, h1, h0Impl, h1Impl], ?_⟩
  rw [mulEqAdd_147 h0 h1, mulEqAdd_147 h0Impl h1Impl, ha.2, hb.2]

theorem h0InProof_3 {a a' : Γ} (ha : DirCondition a a') :
    DirCondition a⁻¹ a'⁻¹ := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [DirCondition, h0, e]
  have h0Impl : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  refine ⟨by simp [h0, h0Impl], ?_⟩
  rw [invNeZeroMulInvCancelEq_4 h0, invNeZeroMulInvCancelEq_4 h0Impl, ha.2]

theorem divEqMulInv {a a' b b' : Γ} (ha : DirCondition a a')
    (hb : DirCondition b b') : DirCondition (a / b) (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h0H1 ha (h0InProof_3 hb)

theorem succPowSucc_32 {a a' : Γ} (ha : DirCondition a a') (n : ℕ) :
    DirCondition (a ^ n) (a' ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact h0H1 ih ha

theorem maxInProof_80 {a a' b b' : Γ} (ha : DirCondition a a')
    (hb : DirCondition b b') : DirCondition (max a b) (max a' b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    rw [h0, e, max_eq_right zero_le, max_eq_right zero_le]
    exact hb
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    rw [h1, e, max_eq_left zero_le, max_eq_left zero_le]
    exact ha
  have h0Impl : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h1Impl : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨⟨fun h => absurd h ?_, fun h => absurd h ?_⟩, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0Impl) (le_max_left _ _))
  · rw [maxIdentity_78 h0 h1, maxIdentity_78 h0Impl h1Impl, ha.2, hb.2]

theorem supInProof_6 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, DirCondition (f i) (g i)) : DirCondition (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact maxInProof_80 (h i) ih

theorem valuationZeroIff {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) : DirCondition (S.w d g) (S.finsuppStrictBound g) :=
  ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩

theorem supInProof_7 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    DirCondition (maxCoordinateValuation (S.w d) v) (maxCoordinateValuation S.finsuppStrictBound v) :=
  supInProof_6 _ _ _ fun i => valuationZeroIff S d (v i)

theorem supInProof_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    DirCondition (maxWronskianRatio D (S.w d) v) (maxWronskianRatio D S.finsuppStrictBound v) :=
  supInProof_6 _ _ _ fun _ =>
    divEqMulInv (valuationZeroIff S d _)
      (succPowSucc_32 (supInProof_7 S d v) 2)

theorem supInProof_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F) :
    DirCondition (matrixIdentityEqToP D (S.w d) δ v)
      (S.finsuppStrictBound ((∏ i, v i) * jjImpl D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / maxCoordinateValuation S.finsuppStrictBound v ^ 4) :=
  divEqMulInv (valuationZeroIff S d _)
    (succPowSucc_32 (supInProof_7 S d v) 4)

theorem primrecSuccBound_12 {a a0 b b0Impl : Γ} (ha : DirCondition a a0)
    (hb : DirCondition b b0Impl) (hba : b0Impl ≤ a0) (ha0 : a0 ≠ 0) :
    primrecSucc (max a b ^ 14) ≤ 14 * primrecSucc a := by
  have ha' : a ≠ 0 := fun h => ha0 (ha.1.1 h)
  rcases le_total b a with h | h
  · rw [max_eq_left h, primrecSuccIdentity_142 ha']
    norm_num
  · have hb' : b ≠ 0 := by
      rintro rfl
      exact ha' (le_antisymm h zero_le)
    have hb0Impl : b0Impl ≠ 0 := fun h' => hb' (hb.1.2 h')
    have h1 : logLeNatAbs b ≤ logLeNatAbs a := by
      rw [hb.2, ha.2]
      exact absurdNotLeLe_3 hb0Impl hba
    have h2 : logLeNatAbs a ≤ logLeNatAbs b := absurdNotLeLe_3 ha' h
    have h3 := (primrecSuccIff_67 ha' hb' (le_antisymm h2 h1)).1 h
    rw [max_eq_right h, primrecSuccIdentity_142 hb']
    push_cast
    omega


theorem maxBound_123 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ' g h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) := by
  have ofMulPow_2 : (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).1 h2
  have hx : w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hg))]
    exact hc g
  have hy : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hh))]
    exact hc h
  have he : jjImpl D δ' g h = jjImpl D δ g h + ((δ' g - δ g - φ * D g) / g * subringIdentity D h -
      (δ' h - δ h - φ * D h) / h * subringIdentity D g) / 2 := by
    simp only [jjImpl, symbol, subringIdentity]
    field_simp
    ring
  have hb : w (((δ' g - δ g - φ * D g) / g * subringIdentity D h -
      (δ' h - δ h - φ * D h) / h * subringIdentity D g) / 2) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h2)]
    refine le_trans (Valuation.map_sub _ _ _) ?_
    rw [map_mul, map_mul]
    refine max_le ?_ ?_
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hx _) (mul_le_mul_right (le_max_right _ _) _)
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hy _) (mul_le_mul_right (le_max_left _ _) _)
  rw [he]
  exact le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl hb)

theorem powBoundInProof_1505 {a b Q N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0) :
    a * b * Q / N ^ 4 ≤ Q / N ^ 2 := by
  calc a * b * Q / N ^ 4 ≤ N * N * Q / N ^ 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' ha hb) Q) _
    _ = Q / N ^ 2 := by
        rw [← sq, show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_left _ _ (pow_ne_zero 2 hN)]

theorem powBoundInProof_1034 {a x y N : Γ} (h : x ≤ y) : a * x ^ 7 / N ≤ a * y ^ 7 / N := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) a) _

theorem leAntisymmSupLeEq_12 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have e : u i = (u ∘ σ) (σ.symm i) := by simp
    rw [e]
    exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem prodBound_37 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (hk : matrixIdentityEqToP D w δ (u ∘ σ) ≤ maxWronskianRatio D w u) :
    w ((∏ i, (u ∘ σ) i) * jjImpl D δ' ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) /
      maxCoordinateValuation w (u ∘ σ) ^ 4 ≤ maxWronskianRatio D w u := by
  set v := u ∘ σ with hvImpl
  have hv0Impl : ∀ i, v i ≠ 0 := fun i => hNeInProof (σ i)
  have hle : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hN : maxCoordinateValuation w v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hv0Impl 0))) (hle 0))
  have hpp : ∀ i j, pp D w v i j ≤ maxWronskianRatio D w u := fun i j => by
    show w (v i * v j * subringIdentity D (v i / v j) ^ 7) / maxCoordinateValuation w v ^ 2 ≤ _
    rw [hvImpl, leAntisymmSupLeEq_12]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ i, σ j))
  have hjj := maxBound_123 D w δ δ' φ h2 hc (div_ne_zero (hv0Impl 1) (hv0Impl 3))
    (div_ne_zero (hv0Impl 2) (hv0Impl 3))
  have hom : ∀ i, w (∏ i, v i) * w (subringIdentity D (v i / v 3)) ^ 7 / maxCoordinateValuation w v ^ 4 ≤ pp D w v i 3 →
      w (∏ i, v i) * w (subringIdentity D (v i / v 3)) ^ 7 / maxCoordinateValuation w v ^ 4 ≤ maxWronskianRatio D w u :=
    fun i h => le_trans h (hpp i 3)
  rw [map_mul, map_pow]
  rcases le_max_iff.1 hjj with h | h
  · refine le_trans (powBoundInProof_1034 h) (le_trans (le_of_eq ?_) hk)
    show _ = w ((∏ i, v i) * jjImpl D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / maxCoordinateValuation w v ^ 4
    rw [map_mul, map_pow]
  rcases le_max_iff.1 h with h | h
  · refine le_trans (powBoundInProof_1034 h) (hom 1 ?_)
    show _ ≤ w (v 1 * v 3 * subringIdentity D (v 1 / v 3) ^ 7) / maxCoordinateValuation w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (subringIdentity D (v 1 / v 3)) ^ 7 / maxCoordinateValuation w v ^ 4
        = w (v 0) * w (v 2) * (w (v 1) * w (v 3) * w (subringIdentity D (v 1 / v 3)) ^ 7) / maxCoordinateValuation w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := powBoundInProof_1505 (hle 0) (hle 2) hN
  · refine le_trans (powBoundInProof_1034 h) (hom 2 ?_)
    show _ ≤ w (v 2 * v 3 * subringIdentity D (v 2 / v 3) ^ 7) / maxCoordinateValuation w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (subringIdentity D (v 2 / v 3)) ^ 7 / maxCoordinateValuation w v ^ 4
        = w (v 0) * w (v 1) * (w (v 2) * w (v 3) * w (subringIdentity D (v 2 / v 3)) ^ 7) / maxCoordinateValuation w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := powBoundInProof_1505 (hle 0) (hle 1) hN

theorem valueNeZero_435 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) : maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
  have hq : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hN : maxCoordinateValuation w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu.ne 0)))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  have hp : pp D w u i j ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ (div_ne_zero h hq))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))))


theorem valuationIdentityLePrimrecSucc_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir)
    (hd : ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u) :
    valuationIdentity_5 u S d ≤ 14 * primrecSucc (maxWronskianRatio D (S.w d) u) := by
  have hu : SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have e := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at e
  have h2 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 ofMulPow_2
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    simpa using hφ g
  show primrecSucc (dEqAdd D (S.w d) (S.δ d) u) ≤ _
  rw [Arithmetic.LevelSeven.dEqAdd, dif_neg hd]
  refine primrecSuccBound_12 (supInProof_8 S d u)
    (supInProof_6 _ _ _ fun k => supInProof_9 S d (S.δ d) (u ∘ Equiv.swap 0 k))
    (Finset.sup_le fun k _ => prodBound_37 D S.finsuppStrictBound S.δ0 (S.δ d) φ h2 hc u hu.ne
      (Equiv.swap 0 k) (le_trans ?_ hJImpl)) (valueNeZero_435 D S.finsuppStrictBound u hu)
  exact Finset.le_sup (f := fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)

namespace HomNegDiteCondEqFalseTheory

theorem withZeroNeZeroIffExistsLt_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem withZeroNeZeroIffExistsLt_13 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe] at ho ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hl | ⟨_, h2⟩
  · exact hl
  · omega

theorem mulEqAdd_189 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  rfl

theorem mulStrictBound_13 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y z : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (hz : z ≠ 0)
    (hz0Impl : logLeNatAbs (S.w d z) = 0) :
    S.w d x < S.w d (y * z) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h
    rw [map_zero, map_mul]
    exact zero_lt_iff.mpr (mul_ne_zero ((S.w d).ne_zero_iff.mpr hy) ((S.w d).ne_zero_iff.mpr hz))
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    have distInProof_13 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
    have distMvPolynomial : S.w d z ≠ 0 := (S.w d).ne_zero_iff.mpr hz
    apply withZeroNeZeroIffExistsLt_2 ((S.w d).ne_zero_iff.mpr hx)
      (by rw [map_mul]; exact mul_ne_zero distInProof_13 distMvPolynomial)
    rw [map_mul, mulEqAdd_189 distInProof_13 distMvPolynomial, hz0Impl, add_zero, S.size, S.size]
    exact withZeroNeZeroIffExistsLt_13 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h

theorem primrecSuccIff_56 (γ : Γ) (h : γ ≠ 0) : γ < 1 ↔ logLeNatAbs γ < 0 ∨ (logLeNatAbs γ = 0 ∧ 0 < primrecSucc γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h1 : ((x : Γ) < 1) ↔ x < 1 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  rw [h1]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, neg_pos]

theorem existsMemEqSupUnivEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} (hO : ArithmeticLevelSevenCondition S.finsuppStrictBound u) (i : Fin 4) :
    S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.finsuppStrictBound (u k))
  have hm' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u m) := hm
  apply le_antisymm (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ i))
  by_contra hle
  have hlt : S.finsuppStrictBound (u i) < S.finsuppStrictBound (u m) := hm ▸ not_le.mp hle
  have h := hO i m
  rw [S.finsuppStrictBound.map_add_eq_of_lt_right hlt, hm'] at h
  exact lt_irrefl _ h

theorem addDistinct_17 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} (hu : SubMatrixRelEqCases D u) (hO : ArithmeticLevelSevenCondition S.finsuppStrictBound u)
    (i j k : Fin 4) :
    (u i + u j) / u k ≠ 0 ∧ logLeNatAbs (S.finsuppStrictBound ((u i + u j) / u k)) < 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : u i + u j ≠ 0 := by
    by_cases hij : i = j
    · subst hij
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (hu.ne i)
    · exact hu.off i j hij
  have hNeInProof : (u i + u j) / u k ≠ 0 := div_ne_zero hs (hu.ne k)
  refine ⟨hNeInProof, ?_⟩
  have hk : 0 < S.finsuppStrictBound (u k) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hu.ne k))
  have h3 : S.finsuppStrictBound ((u i + u j) / u k) < 1 := by
    rw [map_div₀, div_lt_one₀ hk, existsMemEqSupUnivEq_4 hO k]
    exact hO i j
  rcases (primrecSuccIff_56 _ ((Valuation.ne_zero_iff _).mpr hNeInProof)).mp h3 with h | h
  · exact h
  · exact absurd h.2 (by rw [S.hPrimrecSuccEqZero]; exact lt_irrefl 0)

theorem addIdentity_776 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) (d : S.Dir) (i j : Fin 4) :
    S.w d (u i / u j) = 1 ∧ logLeNatAbs (S.w d ((u i + u j) / u 3)) < 0 := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨hNeInProof, hlg⟩ := addDistinct_17 hu hO i j j
    have h1 : S.w d ((u i + u j) / u j) < 1 := by
      refine (primrecSuccIff_56 _ ((Valuation.ne_zero_iff _).mpr hNeInProof)).mpr (Or.inl ?_)
      rw [S.size]
      exact hlg
    have he : (u i + u j) / u j = u i / u j + 1 := by
      rw [add_div, div_self (hu.ne j)]
    rw [he, ← (S.w d).map_one] at h1
    have h2 := Valuation.map_sub_eq_of_lt_right (S.w d) h1
    rwa [add_sub_cancel_right, (S.w d).map_one] at h2
  · rw [S.size]
    exact (addDistinct_17 hu hO i j 3).2

theorem ofLexIdentity_15 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [logLeNatAbs]

theorem mulEqAdd_186 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, ofLexIdentity_15, ofLexIdentity_15, ofLexIdentity_15,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem powEqMul_85 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, ofLexIdentity_15]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_186 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem withZeroNeZeroIffExistsLe_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) :
    logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [ofLexIdentity_15, ofLexIdentity_15]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem subringIdentityIdentity_72 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_145 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {x : F} (h1 : w x = 1) :
    w (D x) = w (subringIdentity D x) := by
  unfold subringIdentity
  rw [map_div₀, h1, div_one]

theorem subringIdentityIdentity_234 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := by
  have hn : maxCoordinateValuation w u = c := by
    unfold maxCoordinateValuation
    simp only [h]
    exact Finset.sup_const Finset.univ_nonempty c
  unfold pp
  rw [map_mul, map_mul, map_pow, h, h, hn, sq, mul_comm (c * c)]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hc hc)

theorem subringIdentityIdentity_99 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ) :
    maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 ∧ ∀ d, maxWronskianRatio D (S.w d) u ≠ 0 ∧
      logLeNatAbs (maxWronskianRatio D (S.w d) u) = 7 * logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
  have hS' := hS
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS'
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  obtain ⟨i0, -, hi0Impl⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
  have hMvPolynomialIdentity_9 : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u i0) := by
    unfold maxCoordinateValuation
    exact hi0Impl
  have hw : ∀ i, S.finsuppStrictBound (u i) = S.finsuppStrictBound (u i0) := by
    intro i
    have hlt : S.finsuppStrictBound (u i + u i0) < S.finsuppStrictBound (-u i0) := by
      rw [Valuation.map_neg, ← hMvPolynomialIdentity_9]
      exact hO i i0
    have e : u i = -u i0 + (u i + u i0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg]
  have h0 : S.finsuppStrictBound (u i0) ≠ 0 := (_root_.map_ne_zero _).mpr (hNeInProof i0)
  have hq : ∀ i, S.finsuppStrictBound (u i / u 3) = 1 := fun i => by rw [map_div₀, hw i, hw 3, div_self h0]
  have hDir := subringIdentityIdentity_234 D S.finsuppStrictBound u h0 hw
  have hom : ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i / u 3) - subringIdentity D (u j / u 3) := by
    intro i j
    rw [← subringIdentityIdentity_72 D (div_ne_zero (hNeInProof i) (hNeInProof 3)) (div_ne_zero (hNeInProof j) (hNeInProof 3))]
    congr 1
    exact (div_div_div_cancel_right₀ (hNeInProof 3) _ _).symm
  obtain ⟨ha0, hlt, hτ1, -⟩ := hτ
  have addBoundCls : S.finsuppStrictBound (τ ^ 2 * subringIdentity D (u 1 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hc : S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have e : subringIdentity D (u 2 / u 3) =
        τ ^ 2 * subringIdentity D (u 1 / u 3) + (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [addBoundCls]), addBoundCls]
  have h3 : subringIdentity D (u 3 / u 3) = 0 := by
    rw [div_self (hNeInProof 3)]
    unfold subringIdentity
    simp
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    have h3Impl := hNeInProof 3
    field_simp
    linear_combination e
  have hw0 : S.finsuppStrictBound (subringIdentity D (u 0 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have eD : D (-(u 1 / u 3) - u 2 / u 3 - 1) = -D (u 1 / u 3) - D (u 2 / u 3) := by
      rw [map_sub D, map_sub D, map_neg D, Derivation.map_one_eq_zero, sub_zero]
    rw [← subringIdentityIdentity_145 D S.finsuppStrictBound (hq 0), hsum, eD]
    calc S.finsuppStrictBound (-D (u 1 / u 3) - D (u 2 / u 3))
        ≤ max (S.finsuppStrictBound (-D (u 1 / u 3))) (S.finsuppStrictBound (D (u 2 / u 3))) := Valuation.map_sub _ _ _
      _ = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
        rw [Valuation.map_neg, subringIdentityIdentity_145 D S.finsuppStrictBound (hq 1),
          subringIdentityIdentity_145 D S.finsuppStrictBound (hq 2), hc, max_self]
  have hk : ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · exact hw0
    · exact le_rfl
    · exact hc.le
    · show S.finsuppStrictBound (subringIdentity D (u 3 / u 3)) ≤ _
      rw [h3, map_zero]
      exact zero_le
  have hb : ∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro i j
    rw [hom]
    exact (Valuation.map_sub _ _ _).trans (max_le (hk i) (hk j))
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 := by
    unfold maxWronskianRatio
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by
        show pp D S.finsuppStrictBound u c.1 c.2 ≤ _
        rw [hDir]
        exact pow_le_pow_left' (hb _ _) 7
    · rw [← hDir 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
        (Finset.mem_univ (1, 3))
  refine ⟨hValueNeZero_27, fun d => ?_⟩
  have lamInProof_82 : S.w d (u 3) ≠ 0 := (_root_.map_ne_zero _).mpr (hNeInProof 3)
  have hvImpl : ∀ i, S.w d (u i) = S.w d (u 3) := fun i => by
    have e := (addIdentity_776 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq lamInProof_82] at e
    exact e
  have hDir_5 := subringIdentityIdentity_234 D (S.w d) u lamInProof_82 hvImpl
  have hSubringIdentityNeRoot_2 : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hle : S.w d (subringIdentity D (u 1 / u 3)) ^ 7 ≤ maxWronskianRatio D (S.w d) u := by
    rw [← hDir_5 1 3]
    unfold maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have hSubringIdentityNePowNeZero : S.w d (subringIdentity D (u 1 / u 3)) ^ 7 ≠ 0 := pow_ne_zero 7 hSubringIdentityNeRoot_2
  have hLtOfLtOfLeDistinct_3 : maxWronskianRatio D (S.w d) u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hSubringIdentityNePowNeZero) hle)
  refine ⟨hLtOfLtOfLeDistinct_3, ?_⟩
  obtain ⟨c, -, hcqImpl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  have hValuation_5 : maxWronskianRatio D (S.w d) u = S.w d (subringIdentity D (u c.1 / u c.2)) ^ 7 := by
    rw [← hDir_5]
    exact hcqImpl
  have hmneImpl : S.w d (subringIdentity D (u c.1 / u c.2)) ≠ 0 := fun h =>
    hLtOfLtOfLeDistinct_3 (by rw [hValuation_5, h, zero_pow (by norm_num)])
  have hm0 : S.finsuppStrictBound (subringIdentity D (u c.1 / u c.2)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero (S.w d)).mp hmneImpl)
  have hSubringIdentityNeRoot : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h1 : logLeNatAbs (S.w d (subringIdentity D (u c.1 / u c.2))) ≤ logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [S.size, S.size]
    exact withZeroNeZeroIffExistsLe_5 hm0 hSubringIdentityNeRoot (hb _ _)
  have h2 : logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3)) ^ 7) ≤ logLeNatAbs (S.w d (subringIdentity D (u c.1 / u c.2)) ^ 7) := by
    rw [← hValuation_5]
    exact withZeroNeZeroIffExistsLe_5 hSubringIdentityNePowNeZero hLtOfLtOfLeDistinct_3 hle
  rw [powEqMul_85 hSubringIdentityNeRoot_2, powEqMul_85 hmneImpl] at h2
  rw [hValuation_5, powEqMul_85 hmneImpl]
  push_cast at h2 ⊢
  linarith

theorem ofLexIdentity_3 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]

theorem mulEqAdd_139 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, ofLexIdentity_3, ofLexIdentity_3, ofLexIdentity_3,
    toAdd_mul]
  rfl

theorem subIdentity_219 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_div, ofLexIdentity_3, ofLexIdentity_3, ofLexIdentity_3,
    toAdd_div]
  rfl

theorem powEqMul_83 (x : Γ) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, ofLexIdentity_3]
    rfl
  | succ n ih =>
    by_cases hx : x = 0
    · subst hx
      simp [logLeNatAbs]
    · rw [pow_succ, mulEqAdd_139 (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

theorem ltOfLtOfLeZeroLtIffLe_3 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hx) h).ne'
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_3, ofLexIdentity_3]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := WithZero.coe_le_coe.1 h
  rcases Prod.Lex.le_iff.1 h' with h1 | h1
  · exact h1.le
  · exact h1.1.le

theorem maxIdentity_132 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (ltOfLtOfLeZeroLtIffLe_3 hx h)]
  · rw [max_eq_left h, max_eq_left (ltOfLtOfLeZeroLtIffLe_3 hy h)]

theorem maxIdentity_167 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ logLeNatAbs (max x y) = logLeNatAbs (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0Impl) (le_max_left _ _)).ne'
  · rw [maxIdentity_132 h0 h1, maxIdentity_132 h0Impl h1Impl, hx.2, hy.2]

theorem supIdentity_31 {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ logLeNatAbs (f i) = logLeNatAbs (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ logLeNatAbs (s.sup f) = logLeNatAbs (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact maxIdentity_167 (h a) ih

theorem mulIdentity_1374 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ logLeNatAbs (x * y) = logLeNatAbs (x' * y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_mul, zero_mul]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, mul_zero, mul_zero]
    exact ⟨Iff.rfl, rfl⟩
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h0Impl h1Impl), ?_⟩
  rw [mulEqAdd_139 h0 h1, mulEqAdd_139 h0Impl h1Impl, hx.2, hy.2]

theorem iffZeroDivIff {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ logLeNatAbs (x / y) = logLeNatAbs (x' / y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_div, zero_div]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, div_zero, div_zero]
    exact ⟨Iff.rfl, rfl⟩
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (div_ne_zero h0 h1) (div_ne_zero h0Impl h1Impl), ?_⟩
  rw [subIdentity_219 h0 h1, subIdentity_219 h0Impl h1Impl, hx.2, hy.2]

theorem powIdentity_1161 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ logLeNatAbs (x ^ n) = logLeNatAbs (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact mulIdentity_1374 ih hx

theorem iffValuationZeroIff {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (d : S.Dir) :
    (maxWronskianRatio D (S.w d) u = 0 ↔ maxWronskianRatio D S.finsuppStrictBound u = 0) ∧ logLeNatAbs (maxWronskianRatio D (S.w d) u) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound u) := by
  have hw : ∀ g, (S.w d g = 0 ↔ S.finsuppStrictBound g = 0) ∧ logLeNatAbs (S.w d g) = logLeNatAbs (S.finsuppStrictBound g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
  have hA : (maxCoordinateValuation (S.w d) u = 0 ↔ maxCoordinateValuation S.finsuppStrictBound u = 0) ∧ logLeNatAbs (maxCoordinateValuation (S.w d) u) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound u) :=
    supIdentity_31 _ _ _ fun i => hw (u i)
  unfold Arithmetic.LevelSeven.maxWronskianRatio Arithmetic.LevelSeven.pp
  exact supIdentity_31 _ _ _ fun c =>
    iffZeroDivIff (hw _) (powIdentity_1161 hA 2)

theorem mulIdentity_1239 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) :
    logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = 14 * logLeNatAbs (maxWronskianRatio D (S.w d) u) := by
  obtain ⟨hL, hu, hB, hF0, hF, -, hZImpl, -⟩ := hS
  have h1 := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h0 : dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u ^ 14 := by
    unfold Arithmetic.LevelSeven.dEqAdd
    rw [dite_cond_eq_false (eq_false hZImpl)]
    show max (maxWronskianRatio D S.finsuppStrictBound u) (univSup_12 D S.finsuppStrictBound S.δ0 u) ^ 14 = _
    rw [max_eq_left hJImpl]
  rw [h1, h0, powEqMul_83, (iffValuationZeroIff S u d).2]
  push_cast
  ring

theorem oneStrictBound_77 {γ : Γ} (h : logLeNatAbs γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
    unfold logLeNatAbs at h
    rw [dif_neg h0, WithZero.unzero_coe] at h
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
    exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem valueNeg_4 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : primrecSucc γ = 0) : logLeNatAbs γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold logLeNatAbs
  unfold primrecSucc at ho
  rw [dif_neg h0, WithZero.unzero_coe] at ho ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    simp at h2
    omega

theorem powBoundInProof_1708 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) (d : S.Dir)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 0 u) < maxWronskianRatio D (S.w d) u) :
    maxWronskianRatio D (S.w d) u ^ 6 *
        S.w d ((u 0 + u 1) / u 3 * jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 56 ≤
      dEqAdd D (S.w d) (S.δ d) u := by
  have hNeInProof : ∀ i, u i ≠ 0 := hS.2.1.ne
  have dirInProof_13 : toFunInvFun 0 u = u := by
    funext i
    simp [toFunInvFun]
  rw [dirInProof_13] at hd
  have hw0 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h2 : S.w d 2 < 1 := by
    apply oneStrictBound_77
    rw [S.size]
    have memComplSingletonIff : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (_root_.map_ne_zero _).mpr two_ne_zero
    exact valueNeg_4 ((_root_.map_ne_zero _).mpr memComplSingletonIff) hw0 (S.hPrimrecSuccEqZero 2)
  have hSubMembership := hS.1.2.1 K F D u hS.2.1 (S.w d) (S.δ d) (q d) h2 (S.ap d) (hS.2.2.2.2.1 d)
  rw [hSubMembership.2.2 hd]
  have hw1 : S.w d (u 1) ≠ 0 := (_root_.map_ne_zero _).mpr (hNeInProof 1)
  have heq : ∀ i, S.w d (u i) = S.w d (u 1) := fun i => by
    have h := (addIdentity_776 hS d i 1).1
    rwa [map_div₀, div_eq_one_iff_eq hw1] at h
  have hnA : Arithmetic.FourTermSeventhPowers.maxCoordinateValuation (S.w d) u = S.w d (u 1) := by
    unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
    simp_rw [heq]
    exact Finset.sup_const Finset.univ_nonempty _
  have hscImpl : Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio (S.w d) u = 1 := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [heq 0, heq 2, heq 3, max_self, min_self, hnA, div_self hw1]
  have hlt : S.w d ((u 0 + u 1) / u 3) < 1 :=
    oneStrictBound_77 (addIdentity_776 hS d 0 1).2
  have h3 : S.w d (u 0 + u 1) < S.w d (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ (hNeInProof 3)).symm
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (hNeInProof 3))) hlt
  have argumentInProof_6 : Arithmetic.LevelSeven.CondSuccCondition D (S.w d) u := ⟨hd, heq 3 ▸ h3, h3⟩
  have hjs : Arithmetic.LevelSeven.maxNonnegative D (S.w d) (S.δ d) u =
      S.w d ((u 0 + u 1) / u 3 * jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_pos argumentInProof_6]
    have e : (∏ i, u i) * Arithmetic.LevelSeven.nonnegativeMaxNonnegative D (S.δ d) u ^ 7 =
        ((u 0 + u 1) / u 3 * jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 *
          (u 0 / u 1 * (u 2 / u 1) * (u 3 / u 1) / u 1 ^ 3) := by
      unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative
      rw [Fin.prod_univ_four]
      field_simp [hNeInProof 0, hNeInProof 1, hNeInProof 2, hNeInProof 3]
    rw [e, map_mul, map_div₀, map_mul, map_mul, (addIdentity_776 hS d 0 1).1,
      (addIdentity_776 hS d 2 1).1, (addIdentity_776 hS d 3 1).1, map_pow,
      map_pow (S.w d) (u 1) 3, hnA, one_mul, one_mul,
      mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 3 hw1), mul_one]
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rw [hscImpl, hjs, one_mul]
  refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
  rw [← pow_mul]

theorem ofLexIdentity_18 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [logLeNatAbs, primrecSucc]

theorem mulEqPrimrecSucc_15 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b ∧ primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [ofLexIdentity_18, toAdd_mul, ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem primrecSuccIdentity_231 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  have h := ofLexIdentity_18 1
  simpa using h

theorem powEqPrimrecSucc_5 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    logLeNatAbs (a ^ n) = n * logLeNatAbs a ∧ primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simpa using primrecSuccIdentity_231
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := mulEqPrimrecSucc_15 (pow_ne_zero n ha) ha
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aEqB_90 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : logLeNatAbs a = logLeNatAbs b)
    (h2 : primrecSucc a = primrecSucc b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [(ofLexIdentity_18 x).1, (ofLexIdentity_18 y).1] at h1
  rw [(ofLexIdentity_18 x).2, (ofLexIdentity_18 y).2, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem primrecSuccPos_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ) (d : S.Dir)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 0 u) < maxWronskianRatio D (S.w d) u)
    (hF : primrecSucc (maxWronskianRatio D (S.w d) u) = 7 * (primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) + 2 * min 0 (primrecSucc (S.w d τ)))) :
    0 < primrecSucc (S.w d τ) := by
  by_contra hFderivEqBy
  have hneg := not_lt.mp hFderivEqBy
  have hu : SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨hom, hlt, hτ1, hτ2⟩ := hτ
  have inlInProof_57 : τ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ1
    exact zero_ne_one hτ1
  have hSizeIdentity_21 : logLeNatAbs (S.w d τ) = 0 := by rw [S.size, hτ1]; exact primrecSuccIdentity_231.1
  have valuationInProof_91 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr inlInProof_57
  have distInProof_13 : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have hz0Impl : logLeNatAbs (S.w d (τ ^ 2)) = 0 := by
    rw [map_pow, (powEqPrimrecSucc_5 valuationInProof_91 2).1, hSizeIdentity_21, mul_zero]
  have hA := mulStrictBound_13 S d hlt (pow_ne_zero 2 inlInProof_57) hz0Impl
  have hc : S.w d (subringIdentity D (u 2 / u 3)) = S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ ^ 2 := by
    have e : subringIdentity D (u 2 / u 3) =
        (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) + subringIdentity D (u 1 / u 3) * τ ^ 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hA, map_mul, map_pow]
  have hc0 : S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ ^ 2 ≠ 0 := mul_ne_zero distInProof_13 (pow_ne_zero 2 valuationInProof_91)
  obtain ⟨-, hC⟩ := subringIdentityIdentity_99 hS ⟨hom, hlt, hτ1, hτ2⟩
  obtain ⟨hE0, hDir_44⟩ := hC d
  have hminImpl : min 0 (primrecSucc (S.w d τ)) = primrecSucc (S.w d τ) := min_eq_right hneg
  rw [hminImpl] at hF
  have hE : maxWronskianRatio D (S.w d) u = S.w d (subringIdentity D (u 2 / u 3)) ^ 7 := by
    rw [hc]
    apply aEqB_90 hE0 (pow_ne_zero 7 hc0)
    · rw [hDir_44, (powEqPrimrecSucc_5 hc0 7).1, (mulEqPrimrecSucc_15 distInProof_13 (pow_ne_zero 2 valuationInProof_91)).1,
        (powEqPrimrecSucc_5 valuationInProof_91 2).1, hSizeIdentity_21]
      push_cast
      ring
    · rw [hF, (powEqPrimrecSucc_5 hc0 7).2, (mulEqPrimrecSucc_15 distInProof_13 (pow_ne_zero 2 valuationInProof_91)).2,
        (powEqPrimrecSucc_5 valuationInProof_91 2).2]
      push_cast
      ring
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hui : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    have h1 := (addIdentity_776 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hu3] at h1
    exact h1
  have hnA : maxCoordinateValuation (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hui i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hpp : pp D (S.w d) u 2 3 = maxWronskianRatio D (S.w d) u := by
    rw [hE, pp, hnA, map_mul, map_mul, map_pow, hui 2, div_eq_iff (pow_ne_zero 2 hu3), sq]
    exact mul_comm _ _
  have dirInProof_13 : toFunInvFun 0 u = u := by
    funext i
    simp [toFunInvFun]
  rw [dirInProof_13] at hd
  have hle : maxWronskianRatio D (S.w d) u ≤ pairedWronskianRatio D (S.w d) u := by
    rw [← hpp]
    exact le_max_right _ _
  exact absurd hd (not_lt.mpr hle)

theorem subLeMax_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ g h : F) (h2 : (2 : F) ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hbg : w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (tendstoInProof_16 : w (δ' h - δ h - φ * D h) ≤ w 2 * w h) :
    w (jjImpl D δ' g h - jjImpl D δ g h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
  have key : jjImpl D δ' g h - jjImpl D δ g h =
      (δ' g - δ g - φ * D g) / (2 * g) * subringIdentity D h - (δ' h - δ h - φ * D h) / (2 * h) * subringIdentity D g := by
    simp only [jjImpl, symbol, subringIdentity]
    field_simp
    ring
  have hA : w ((δ' g - δ g - φ * D g) / (2 * g)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' g - δ g - φ * D g) * w ((2 * g)⁻¹) ≤ w (2 * g) * w ((2 * g)⁻¹) := by
          rw [map_mul w (2 : F) g]
          exact mul_le_mul_of_nonneg_right hbg zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hg), map_one]
  have hB : w ((δ' h - δ h - φ * D h) / (2 * h)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' h - δ h - φ * D h) * w ((2 * h)⁻¹) ≤ w (2 * h) * w ((2 * h)⁻¹) := by
          rw [map_mul w (2 : F) h]
          exact mul_le_mul_of_nonneg_right tendstoInProof_16 zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hh), map_one]
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hA).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hB).trans (le_max_left _ _)

theorem symbolMapNegGt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : jjImpl D δ (-g) (-h) = jjImpl D (fun x => -δ (-x)) g h := by
  simp only [jjImpl, symbol, map_neg, neg_mul_neg]
  ring

theorem mulBoundInProof_282 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (g : F) :
    w (-δ (-g) - δ g - 0 * g) ≤ w 2 * w g := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have := hA.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  have e : -δ (-g) - δ g - 0 * g = 0 - δ g - δ (-g) := by ring
  rw [e]
  simpa using this

theorem subringIdentityBound_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {τ : F} (hτ : SubringIdentityCondition u S τ) :
    S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  have e : subringIdentity D (u 2 / u 3) =
      (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) + τ ^ 2 * subringIdentity D (u 1 / u 3) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hτ.2.1.le ?_)
  rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]

theorem existsMemEqSupUnivEq_7 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : ArithmeticLevelSevenCondition w u) (j : Fin 4) : w (u j) = maxCoordinateValuation w u := by
  obtain ⟨i0, -, hi0Impl⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have e : maxCoordinateValuation w u = w (u i0) := hi0Impl
  have hlt : w (u j + u i0) < w (u i0) := e ▸ hO j i0
  have : u j = -u i0 + (u j + u i0) := by ring
  rw [e, this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]),
    Valuation.map_neg]

theorem subringIdentityBound_36 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) :
    S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧
      ∀ d, S.finsuppStrictBound (jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := id hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero (hu.ne 2) (hu.ne 3)
  have h2InProof_4 : S.finsuppStrictBound ((2 : ℕ) : F) = S.finsuppStrictBound 2 := by norm_num
  have hba := subringIdentityBound_11 hτ
  have hnA := existsMemEqSupUnivEq_7 S.finsuppStrictBound u hO
  have hjk : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 := by
    have h1 : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u ≤ univSup_12 D S.finsuppStrictBound S.δ0 u := by
      unfold univSup_12
      have := Finset.le_sup (f := fun k : Fin 4 => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ 0)
      simpa using this
    have h3 := h1.trans hJImpl
    rw [(subringIdentityIdentity_99 hS hτ).1] at h3
    have hn : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
      rw [← hnA 0]
      exact (_root_.map_ne_zero _).mpr (hu.ne 0)
    have e : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold matrixIdentityEqToP
      rw [map_mul, map_prod, Fin.prod_univ_four, hnA 0, hnA 1, hnA 2, hnA 3, map_pow,
        show maxCoordinateValuation S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u = maxCoordinateValuation S.finsuppStrictBound u ^ 4 by
          simp only [pow_succ, pow_zero, one_mul]]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)
    rwa [e] at h3
  have hj1 : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hjk
  have hmax : max (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) =
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := max_eq_left hba
  have hA0Impl : S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rw [neg_div, neg_div, symbolMapNegGt]
    have hd := subLeMax_28 D S.finsuppStrictBound S.δ0 (fun x => -S.δ0 (-x)) 0 (u 1 / u 3) (u 2 / u 3)
      h2 ha hb (by have := mulBoundInProof_282 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity (u 1 / u 3); simpa using this)
      (by have := mulBoundInProof_282 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity (u 2 / u 3); simpa using this)
    rw [hmax] at hd
    have e : jjImpl D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) =
        (jjImpl D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) - jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) +
          jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hd hj1)
  refine ⟨hA0Impl, fun d => ?_⟩
  obtain ⟨φ, hφ⟩ := S.compat d
  have hd := subLeMax_28 D S.finsuppStrictBound S.δ0 (S.δ d) φ (-u 1 / u 3) (-u 2 / u 3) h2
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3))
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3))
    (by rw [← h2InProof_4]; exact hφ _) (by rw [← h2InProof_4]; exact hφ _)
  have hom : ∀ i, subringIdentity D (-u i / u 3) = subringIdentity D (u i / u 3) := by
    intro i
    simp only [subringIdentity, neg_div, map_neg, div_neg, neg_neg]
  rw [hom, hom, hmax] at hd
  have e : jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) =
      (jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) - jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) +
        jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hd hA0Impl)


theorem subringIdentityStrictBound_6 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hA : S.finsuppStrictBound (prodMemF D S.δ0 q0 u) ^ 7 < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 14)
    (hj : S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) (d : S.Dir) :
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
  obtain ⟨hL, hu, hB, hF0, finiteDimensionalInProof_43, -⟩ := hS
  have hU := hL.1.2.2.2
  have h3 : u 3 ≠ 0 := hu.ne 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hg' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) h3
  have key := hU K F D u hu S q0 q hB hF0 finiteDimensionalInProof_43 d _ _ hg hg'
  have hom : ∀ x : F, subringIdentity D (-x) = subringIdentity D x := by
    intro x
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  set A := S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) with hAEqAdd
  have hA0Impl : A ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have hToRealEqENNReal : 0 < A ^ 2 := pow_pos (zero_lt_iff.mpr hA0Impl) 2
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have valuationInProof_89 : S.finsuppStrictBound (τ ^ 2 * subringIdentity D (u 1 / u 3)) = A := by
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hc : S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = A := by
    rw [← valuationInProof_89]
    exact Valuation.map_eq_of_sub_lt _ (by rw [valuationInProof_89]; exact hτ.2.1)
  have hsize : size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ A := by
    unfold size
    refine max_le hj (max_le ?_ ?_)
    · rw [neg_div, hom]
    · rw [neg_div, hom, hc]
  have hdiff : S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) < A ^ 2 := by
    refine lt_of_le_of_lt key ?_
    calc S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 ≤ S.finsuppStrictBound 2 * A ^ 2 :=
          by gcongr
      _ < A ^ 2 := mul_lt_of_lt_one_left hToRealEqENNReal h2
  have hA2 : S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < A ^ 2 := by
    by_contra hcon'
    have hcon := not_lt.mp hcon'
    have h7 : A ^ 14 ≤ S.finsuppStrictBound (prodMemF D S.δ0 q0 u) ^ 7 := by
      calc A ^ 14 = (A ^ 2) ^ 7 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left' hcon 7
    exact absurd hA (not_lt.mpr h7)
  have hsplit : prodMemF D (S.δ d) (q d) u =
      (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) + prodMemF D S.δ0 q0 u := by ring
  rw [hsplit]
  exact Valuation.map_add_lt _ hdiff hA2

theorem oneStrictBound_138 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ < 0) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    left
    exact hl
  exact key

theorem oneStrictBound_81 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : 0 < primrecSucc γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem xEqY_79 (x y : Γ) (h : x ^ 2 = y ^ 2) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))

theorem addEqSubringIdentity_11 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ) (d : S.Dir)
    (valuationInProof_91 : 0 < primrecSucc (S.w d τ)) (hH : S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2)
    (hj : S.finsuppStrictBound (jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * jjImpl D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * subringIdentity D (u 1 / u 3)) := by
  have hu := hS.2.1
  have logHeightInProof_12 := hS.1.1.2.1
  have finiteDimensionalInProof_43 := hS.2.2.2.2.1 d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h3 : u 3 ≠ 0 := hu.ne 3
  have hSupportEqBy_5 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have hh2Impl : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp
    linear_combination hSupportEqBy_5
  have dirInProof_14 : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [hh2Impl, neg_div]
    ring
  have hom : ∀ x : F, subringIdentity D (-x) = subringIdentity D x := by
    intro x
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have inlInProof_57 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hz0Impl : logLeNatAbs (S.w d (τ ^ 2)) = 0 := by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [logLeNatAbs]
    rfl
  have hLogIdentity_69 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * subringIdentity D (u 2 / u 3) := by
    have h2' : u 2 ≠ 0 := hu.ne 2
    rw [hh2Impl, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, subringIdentity]
    field_simp
  set v := S.w d with hvImpl
  set δ := S.δ d with hδ
  set Q := q d with hQ
  set g := -u 1 / u 3 with hgdef
  set h := (u 0 + u 1) / u 3 with isLocalInProof
  set a := subringIdentity D (u 1 / u 3) with hAEqAdd_2
  set c := subringIdentity D (u 2 / u 3) with hCEqAdd
  have hga : subringIdentity D g = a := by rw [hgdef, neg_div, hom]
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have listHeightLog : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have ha0 : a ≠ 0 := hτ.1
  have hAlgebraMapEqFinitePlace : v a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hZeroLtIffIdentity_9 : S.finsuppStrictBound a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hRootDistinct_4 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr inlInProof_57
  have tr : ∀ x : F, S.finsuppStrictBound x < S.finsuppStrictBound (a ^ 2) → v x < v (a ^ 2 * τ ^ 2) :=
    fun x hx => mulStrictBound_13 S d hx (pow_ne_zero 2 inlInProof_57) hz0Impl
  have hOneStrictBound_8 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hPrimrecSuccEqZero_2 : v 2 < 1 := by
    have := mulStrictBound_13 S d (x := 2) (y := 1) (z := 1) (by rw [map_one]; exact hOneStrictBound_8)
      one_ne_zero (by rw [map_one]; simp [logLeNatAbs]; rfl)
    rwa [mul_one, map_one] at this
  have hLeTransIdentity_44 := (addIdentity_776 hS d 0 1).2
  have hAddEqLinearCombination : v (u 2 / u 3) = 1 := (addIdentity_776 hS d 2 3).1
  have hDegIdentity_2 : v h < 1 := oneStrictBound_138 _ ((_root_.map_ne_zero _).mpr listHeightLog) hLeTransIdentity_44
  have derivationInProof_133 : S.finsuppStrictBound h < 1 := oneStrictBound_138 _ ((_root_.map_ne_zero _).mpr listHeightLog)
    (by rw [← S.size d]; exact hLeTransIdentity_44)
  have hAddEqNegDiv_2 : v (1 + h) = 1 := by rw [dirInProof_14, neg_div, Valuation.map_neg, hAddEqLinearCombination]
  have hAddSubCancelRightIdentity : v τ < 1 :=
    oneStrictBound_81 _ hRootDistinct_4 (by rw [hvImpl, S.size, hτ.2.2.1]; simp [logLeNatAbs]; rfl) valuationInProof_91
  have hlt := mulStrictBound_13 S d hτ.2.1 (pow_ne_zero 2 inlInProof_57) hz0Impl
  have hc : v c = v (a * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    rw [show c - a * τ ^ 2 = c - τ ^ 2 * a by ring]
    exact hlt
  have isHomogeneousTotalDegree_4 : D h = -(u 2 / u 3) * c := hLogIdentity_69
  have hPowIdentity_721 : v (D h) = v (a * τ ^ 2) := by
    rw [isHomogeneousTotalDegree_4, map_mul, Valuation.map_neg, hAddEqLinearCombination, one_mul, hc]
  have L := (logHeightInProof_12 K F D u hu v δ Q hPrimrecSuccEqZero_2 (S.ap d) finiteDimensionalInProof_43 g h g hg0 listHeightLog hg0).2.2.2 hDegIdentity_2.le hAddEqNegDiv_2
  rw [hga] at L
  set E := (1 + h) ^ 2 * natDegreeIdentity D δ Q g (1 + h) - h ^ 2 * natDegreeIdentity D δ Q g h - h * a * (subringIdentity D h - a)
    with hBallIdentity_2
  have hform : natDegreeIdentity D δ Q g (1 + h) = prodMemF D δ Q u := by
    rw [dirInProof_14]
    rfl
  have key : (h * jjImpl D δ g h) ^ 2 = -(a * D h) + ((1 + h) ^ 2 * prodMemF D δ Q u + -E + h * a ^ 2 +
      -(Q g / g ^ 2 * D h ^ 2) + -(Q h * a ^ 2) + -(a * h * D h)) := by
    rw [hBallIdentity_2, hform]
    have hSubringIdentityIdentity_6 : subringIdentity D h = D h / h := rfl
    simp only [natDegreeIdentity, hga, hSubringIdentityIdentity_6]
    field_simp
    ring
  set T := v (a ^ 2 * τ ^ 2) with hT
  have hM : v (-(a * D h)) = T := by
    rw [Valuation.map_neg, map_mul, hPowIdentity_721, hT, map_mul, map_mul, map_pow, map_pow, pow_two (v a),
      mul_assoc]
  have hBMembershipEqLtOfLtOfLe : 0 < S.finsuppStrictBound (a ^ 2) := by
    rw [map_pow]
    exact pow_pos (zero_lt_iff.mpr hZeroLtIffIdentity_9) 2
  have b1Impl : v ((1 + h) ^ 2 * prodMemF D δ Q u) < T := by
    rw [map_mul, map_pow, hAddEqNegDiv_2, one_pow, one_mul]
    exact tr _ (by rw [map_pow]; exact hH)
  have b2Impl : v (-E) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt L ?_
    rcases max_choice (v (jjImpl D δ g (1 + h))) (v a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two]
      have hj' : S.finsuppStrictBound (jjImpl D δ g (1 + h)) ≤ S.finsuppStrictBound a := by rw [dirInProof_14]; exact hj
      calc S.finsuppStrictBound 2 * S.finsuppStrictBound (jjImpl D δ g (1 + h)) * S.finsuppStrictBound a ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound a * S.finsuppStrictBound a := by gcongr
        _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound a * S.finsuppStrictBound a) := mul_assoc _ _ _
        _ < S.finsuppStrictBound a * S.finsuppStrictBound a :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hZeroLtIffIdentity_9 hZeroLtIffIdentity_9)) hOneStrictBound_8
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two, mul_assoc]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hZeroLtIffIdentity_9 hZeroLtIffIdentity_9)) hOneStrictBound_8
  have b3Impl : v (h * a ^ 2) < T := by
    apply tr
    rw [map_mul]
    exact mul_lt_of_lt_one_left hBMembershipEqLtOfLtOfLe derivationInProof_133
  have b4Impl : v (-(Q g / g ^ 2 * D h ^ 2)) < T := by
    rw [Valuation.map_neg, map_mul, map_div₀, map_pow, map_pow, hPowIdentity_721]
    have hq : v (Q g) / v g ^ 2 ≤ 1 := by
      have hg2 : 0 < v g ^ 2 := pow_pos (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hg0)) 2
      rw [div_le_one₀ hg2]
      exact finiteDimensionalInProof_43.bound g
    have hsmImpl : v (a * τ ^ 2) ^ 2 < T := by
      rw [hT, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
      have hpos : 0 < v a ^ 2 * v τ ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 hAlgebraMapEqFinitePlace) (pow_ne_zero 2 hRootDistinct_4))
      have ht2Impl : v τ ^ 2 < 1 := pow_lt_one₀ zero_le hAddSubCancelRightIdentity two_ne_zero
      calc v a ^ 2 * v τ ^ (2 * 2) = v τ ^ 2 * (v a ^ 2 * v τ ^ 2) := by
            rw [pow_mul, pow_two (v τ ^ 2)]; ac_rfl
        _ < v a ^ 2 * v τ ^ 2 := mul_lt_of_lt_one_left hpos ht2Impl
    calc v (Q g) / v g ^ 2 * v (a * τ ^ 2) ^ 2 ≤ 1 * v (a * τ ^ 2) ^ 2 := by gcongr
      _ = v (a * τ ^ 2) ^ 2 := one_mul _
      _ < T := hsmImpl
  have isPrimeMemOrMem : S.finsuppStrictBound (h ^ 2 * a ^ 2) < S.finsuppStrictBound (a ^ 2) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hBMembershipEqLtOfLtOfLe (by rw [map_pow]; exact pow_lt_one₀ zero_le derivationInProof_133 two_ne_zero)
  have pointSubmoduleLePow : v (-(Q h * a ^ 2)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ isPrimeMemOrMem)
    rw [map_mul, map_mul, map_pow]
    gcongr
    rw [map_pow]
    exact finiteDimensionalInProof_43.bound h
  have phiInProof : v (-(a * h * D h)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ (by rw [map_mul]; exact mul_lt_of_lt_one_left hBMembershipEqLtOfLtOfLe derivationInProof_133))
    rw [map_mul, map_mul, hPowIdentity_721, map_mul, map_mul, map_pow, map_pow]
    have ht2Impl : v τ ^ 2 ≤ 1 := (pow_lt_one₀ zero_le hAddSubCancelRightIdentity two_ne_zero).le
    calc v a * v h * (v a * v τ ^ 2) ≤ v a * v h * (v a * 1) := by gcongr
      _ = v h * v a ^ 2 := by rw [mul_one, pow_two]; ac_rfl
  have hB : v ((1 + h) ^ 2 * prodMemF D δ Q u + -E + h * a ^ 2 + -(Q g / g ^ 2 * D h ^ 2) +
      -(Q h * a ^ 2) + -(a * h * D h)) < T :=
    v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt b1Impl b2Impl) b3Impl) b4Impl) pointSubmoduleLePow) phiInProof
  have hsq : v (h * jjImpl D δ g h) ^ 2 = v (τ * a) ^ 2 := by
    rw [← map_pow, key, Valuation.map_add_eq_of_lt_left _ (by rw [hM]; exact hB), hM, hT,
      ← map_pow]
    congr 1
    ring
  exact xEqY_79 _ _ hsq

theorem oneStrictBound_139 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : 0 < primrecSucc γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem addEqSubringIdentity_6 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ) (d : S.Dir)
    (valuationInProof_91 : 0 < primrecSucc (S.w d τ))
    (hI : S.w d ((u 0 + u 1) / u 3 * jjImpl D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * subringIdentity D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * subringIdentity D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hA : IsHomogeneousSubalgebraCondition 2 (S.w d) (S.δ d) := S.ap d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hAddEqLinearCombination : S.w d (u 2 / u 3) = 1 := (addIdentity_776 hS d 2 3).1
  have hSupportEqBy_5 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have hh2Impl : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp [hu.ne 3]
    linear_combination hSupportEqBy_5
  rw [neg_div] at hI
  set v := S.w d with hvImpl
  set δ := S.δ d with hδ
  set g := u 1 / u 3 with hg
  set h := (u 0 + u 1) / u 3 with hh
  have hg0 : g ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have listHeightLog : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hValueNonneg : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have hsum : v (δ g + δ (-g)) ≤ v 2 * v g := by
    have := hA.add g (-g)
    rw [add_neg_cancel, hValueNonneg, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    calc v (δ g + δ (-g)) = v (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := this
  have hidImpl : h * jjImpl D δ g h - h * jjImpl D δ (-g) h = (δ g + δ (-g)) * D h / (2 * g) := by
    simp only [jjImpl, symbol, map_neg]
    field_simp
    ring
  have isHomogeneousTotalDegree_4 : v (D h) = v (subringIdentity D (u 2 / u 3)) := by
    rw [hh2Impl, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Valuation.map_neg, subringIdentity,
      map_div₀ v, hAddEqLinearCombination, div_one]
  have hdiff : v (h * jjImpl D δ g h - h * jjImpl D δ (-g) h) ≤ v (subringIdentity D (u 2 / u 3)) := by
    rw [hidImpl, ← isHomogeneousTotalDegree_4, map_div₀, map_mul, map_mul]
    have hNeInProof : v 2 * v g ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
      ((_root_.map_ne_zero _).mpr hg0)
    rw [div_le_iff₀ (zero_lt_iff.mpr hNeInProof), mul_comm (v (D h))]
    exact mul_le_mul_of_nonneg_right hsum zero_le
  have inlInProof_57 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hlt := mulStrictBound_13 S d hτ.2.1 (pow_ne_zero 2 inlInProof_57) (by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [logLeNatAbs]
    rfl)
  have hc : v (subringIdentity D (u 2 / u 3)) = v (subringIdentity D g * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    calc v (subringIdentity D (u 2 / u 3) - subringIdentity D g * τ ^ 2) = v (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D g) := by
          rw [mul_comm (subringIdentity D g)]
      _ < _ := hlt
  have hAddSubCancelRightIdentity : v τ < 1 := oneStrictBound_139 _ ((_root_.map_ne_zero _).mpr inlInProof_57)
    (by rw [hvImpl, S.size, hτ.2.2.1]; simp [logLeNatAbs]; rfl) valuationInProof_91
  have ha0 : v (subringIdentity D g) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have hRootDistinct_3 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr inlInProof_57
  have finsuppSingle_53 : v (subringIdentity D g * τ ^ 2) < v (τ * subringIdentity D g) := by
    rw [map_mul, map_mul, map_pow, pow_two]
    calc v (subringIdentity D g) * (v τ * v τ) = v τ * (v τ * v (subringIdentity D g)) := by
          rw [mul_comm, mul_assoc]
      _ < 1 * (v τ * v (subringIdentity D g)) :=
          mul_lt_mul_of_pos_right hAddSubCancelRightIdentity (zero_lt_iff.mpr (mul_ne_zero hRootDistinct_3 ha0))
      _ = v τ * v (subringIdentity D g) := one_mul _
  rw [← hI]
  apply Valuation.map_eq_of_sub_lt
  rw [hI]
  exact lt_of_le_of_lt (hdiff.trans hc.le) finsuppSingle_53


theorem xEqMultiplicative_3 (x : Γ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (n : ℤ),
      x = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨(ofLex (Multiplicative.toAdd y)).1, (ofLex (Multiplicative.toAdd y)).2, rfl⟩

theorem multiplicativeEqR_10 (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [logLeNatAbs]

theorem primrecSuccIdentity_199 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [primrecSucc]

theorem multiplicativeIdentity_22 (a b : ℝ) (m k : ℤ) :
    ((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
        ((Multiplicative.ofAdd (toLex (b, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (a + b, m + k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rfl

theorem mulEqPrimrecSucc_4 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, m, rfl⟩ := xEqMultiplicative_3 x hx
  obtain ⟨b, k, rfl⟩ := xEqMultiplicative_3 y hy
  rw [multiplicativeIdentity_22]
  constructor
  · simp only [multiplicativeEqR_10]
  · simp only [primrecSuccIdentity_199]
    ring

theorem powEqPrimrecSucc_3 (x : Γ) (hx : x ≠ 0) (n : ℕ) :
    logLeNatAbs (x ^ n) = n * logLeNatAbs x ∧ primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, multiplicativeEqR_10, primrecSuccIdentity_199]
    simp
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_4 _ _ (pow_ne_zero _ hx) hx).1,
      (mulEqPrimrecSucc_4 _ _ (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem yNePrimrecSucc_4 (x y : Γ) (hx : x ≠ 0) (h : x ≤ y) (hl : logLeNatAbs x = logLeNatAbs y) :
    y ≠ 0 ∧ primrecSucc y ≤ primrecSucc x := by
  have hy : y ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hx).trans_le h)
  refine ⟨hy, ?_⟩
  obtain ⟨a, m, rfl⟩ := xEqMultiplicative_3 x hx
  obtain ⟨b, k, rfl⟩ := xEqMultiplicative_3 y hy
  simp only [multiplicativeEqR_10] at hl
  simp only [primrecSuccIdentity_199]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact absurd hl (ne_of_lt h)
  · simp only at h
    omega

theorem primrecSuccBound_14 (e t α R : Γ) (he : e ≠ 0) (ht : t ≠ 0) (hα : α ≠ 0)
    (hX : e ^ 6 * (t * α) ^ 56 ≤ R) (hR : logLeNatAbs R = 14 * logLeNatAbs e) (hOneIdentity_13 : logLeNatAbs e = 7 * logLeNatAbs α)
    (htlImpl : logLeNatAbs t = 0) (subgroupZMod_3 : primrecSucc e = 7 * primrecSucc α) :
    primrecSucc R ≤ 14 * primrecSucc e + 56 * primrecSucc t := by
  have addBoundCls : t * α ≠ 0 := mul_ne_zero ht hα
  have h1 := mulEqPrimrecSucc_4 t α ht hα
  have h2 := powEqPrimrecSucc_3 e he 6
  have h3 := powEqPrimrecSucc_3 (t * α) addBoundCls 56
  have h4 := mulEqPrimrecSucc_4 (e ^ 6) ((t * α) ^ 56) (pow_ne_zero _ he) (pow_ne_zero _ addBoundCls)
  have hY : e ^ 6 * (t * α) ^ 56 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ addBoundCls)
  have hl : logLeNatAbs (e ^ 6 * (t * α) ^ 56) = logLeNatAbs R := by
    rw [h4.1, h2.1, h3.1, h1.1, hR, hOneIdentity_13, htlImpl]
    push_cast
    ring
  have h5 := (yNePrimrecSucc_4 _ _ hY hX hl).2
  rw [h4.2, h2.2, h3.2, h1.2] at h5
  push_cast at h5
  omega

end HomNegDiteCondEqFalseTheory

theorem valuationIdentityLePrimrecSucc {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 0 u) < maxWronskianRatio D (S.w d) u) :
    valuationIdentity_5 u S d ≤ 14 * primrecSucc (maxWronskianRatio D (S.w d) u) + 56 * lamIdentityBlockSize S τ d := by
  open HomNegDiteCondEqFalseTheory in
  obtain ⟨hC0Impl, carrierInProof_16⟩ := subringIdentityIdentity_99 hS hτ
  have hA0Impl := powLtMax hS
  rw [max_eq_left hJImpl, hC0Impl, ← pow_mul] at hA0Impl
  obtain ⟨hj0, hjd⟩ := HomNegDiteCondEqFalseTheory.subringIdentityBound_36 hS hτ hJImpl
  have hH := HomNegDiteCondEqFalseTheory.subringIdentityStrictBound_6 hS hτ hA0Impl hj0 d
  have finiteDimensionalInProof_43 := primrecSuccIdentity_29 hS hτ d
  have valuationInProof_91 := HomNegDiteCondEqFalseTheory.primrecSuccPos_2 hS hτ d hd finiteDimensionalInProof_43
  have hI := HomNegDiteCondEqFalseTheory.addEqSubringIdentity_11 hS hτ d valuationInProof_91 hH (hjd d)
  have hJ2 := HomNegDiteCondEqFalseTheory.addEqSubringIdentity_6 hS hτ d valuationInProof_91 hI
  have hE := HomNegDiteCondEqFalseTheory.powBoundInProof_1708 hS d hd
  rw [hJ2, map_mul] at hE
  have hD := HomNegDiteCondEqFalseTheory.mulIdentity_1239 hS hJImpl d
  obtain ⟨hNeInProof, hlg⟩ := carrierInProof_16 d
  have inlInProof_57 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have ht0Impl : S.w d τ ≠ 0 := (_root_.map_ne_zero _).mpr inlInProof_57
  have hα : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have htlImpl : logLeNatAbs (S.w d τ) = 0 := by
    rw [S.size, hτ.2.2.1]
    simp [logLeNatAbs]
    rfl
  have subgroupZMod_3 : primrecSucc (maxWronskianRatio D (S.w d) u) = 7 * primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [finiteDimensionalInProof_43, min_eq_left valuationInProof_91.le]
    ring
  have hk := HomNegDiteCondEqFalseTheory.primrecSuccBound_14 _ _ _ _ hNeInProof ht0Impl hα hE hD hlg htlImpl subgroupZMod_3
  have hToSubringEqOne : primrecSucc (S.w d τ) ≤ lamIdentityBlockSize S τ d := le_max_of_le_left (le_max_right _ _)
  show primrecSucc (dEqAdd D (S.w d) (S.δ d) u) ≤ _
  omega

theorem primrecSuccIff_42 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, dif_neg hx, dif_neg hy, WithZero.unzero_coe, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff, neg_le_neg_iff]

theorem xLtY_14 {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  refine not_le.mp fun hle => ?_
  rcases (primrecSuccIff_42 hy hx).mp hle with h' | ⟨h', _⟩ <;> linarith

theorem primrecSuccBound_25 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hle : x ≤ y) (h : logLeNatAbs x = logLeNatAbs y) :
    primrecSucc y ≤ primrecSucc x := by
  rcases (primrecSuccIff_42 hx hy).mp hle with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem mulEqPrimrecSucc_14 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  have hxy : ((a : Γ) * (b : Γ)) ≠ 0 := mul_ne_zero hx hy
  rw [← WithZero.coe_mul] at hxy ⊢
  simp only [logLeNatAbs, primrecSucc, dif_neg hx, dif_neg hy, dif_neg hxy, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem primrecSuccIdentity_162 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  simp only [logLeNatAbs, primrecSucc, dif_neg h]
  constructor <;> rfl

theorem powEqPrimrecSucc_4 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    logLeNatAbs (x ^ n) = n * logLeNatAbs x ∧ primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simpa using primrecSuccIdentity_162
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_14 (pow_ne_zero n hx) hx).1,
      (mulEqPrimrecSucc_14 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast; constructor <;> ring

theorem primrecSuccIdentity_81 {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = -logLeNatAbs x ∧ primrecSucc x⁻¹ = -primrecSucc x := by
  have h := mulEqPrimrecSucc_14 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, primrecSuccIdentity_162.1, primrecSuccIdentity_162.2] at h
  constructor <;> linarith [h.1, h.2]

theorem valuationNeZeroIffLt_5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hd0Impl : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · subst hg; simpa [zero_lt_iff] using hd0Impl
  apply xLtY_14 hd0Impl
  rw [S.size, S.size]
  have hg0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((primrecSuccIff_42 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]⟩

theorem valuationMapAddEqOfLtLeftEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hgh : S.finsuppStrictBound (g - h) < S.finsuppStrictBound h) : S.w d g = S.w d h := by
  have := valuationNeZeroIffLt_5 S d hgh
  have e : g = h + (g - h) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ this]

theorem addStrictBound_12 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) :
    (∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) ∧ (∀ d i, S.w d (u i) = maxCoordinateValuation (S.w d) u) ∧
      ∀ d i j, S.w d (u i + u j) < S.w d (u j) := by
  have hO : ArithmeticLevelSevenCondition S.finsuppStrictBound u := hS.2.2.2.2.2.2.2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
  have hnA : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u k) := hk
  have h0 : ∀ i, S.finsuppStrictBound (u i) = S.finsuppStrictBound (u k) := by
    intro i
    have h1 : S.finsuppStrictBound (u i + u k) < S.finsuppStrictBound (u k) := by rw [← hnA]; exact hO i k
    have e : u i = (u i + u k) - u k := by ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h1]
  have hd : ∀ d i, S.w d (u i) = S.w d (u k) := by
    intro d i
    have h1 : S.finsuppStrictBound (u i - -u k) < S.finsuppStrictBound (-u k) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hnA]; exact hO i k
    rw [valuationMapAddEqOfLtLeftEq_2 S d h1, Valuation.map_neg]
  have hnd : ∀ d, maxCoordinateValuation (S.w d) u = S.w d (u k) := by
    intro d
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hd d i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ k)
  refine ⟨fun i => (h0 i).trans hnA.symm, fun d i => (hd d i).trans (hnd d).symm, ?_⟩
  intro d i j
  apply valuationNeZeroIffLt_5 S d
  rw [h0 j, ← hnA]
  exact hO i j

theorem univIdentity_62 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
    (Finset.sup_le fun i _ => ?_)
  have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
  simpa using this

theorem equivSwap_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) : SubMatrixRelEqCases D (toFunInvFun 1 u) := by
  have e : ∀ i, toFunInvFun 1 u i = u (Equiv.swap 1 2 i) := fun i => rfl
  refine ⟨?_, fun i => by rw [e]; exact hu.ne _, fun i j hij => by
    rw [e, e]; exact hu.off _ _ ((Equiv.swap 1 2).injective.ne hij), ?_⟩
  · rw [show (∑ i, toFunInvFun 1 u i) = ∑ i, u (Equiv.swap 1 2 i) from rfl,
      Equiv.sum_comp (Equiv.swap 1 2) u]
    exact hu.eq
  · obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    refine ⟨Equiv.swap 1 2 i, Equiv.swap 1 2 j, ?_⟩
    rw [e, e, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h

theorem univIdentityEquivEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) :
    maxCoordinateValuation w (toFunInvFun 1 u) = maxCoordinateValuation w u ∧ maxWronskianRatio D w (toFunInvFun 1 u) = maxWronskianRatio D w u := by
  have hA : maxCoordinateValuation w (toFunInvFun 1 u) = maxCoordinateValuation w u :=
    univIdentity_62 (fun i => w (u i)) (Equiv.swap 1 2)
  refine ⟨hA, ?_⟩
  show Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w (toFunInvFun 1 u) c.1 c.2) =
    Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  rw [← univIdentity_62 (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Equiv.prodCongr (Equiv.swap 1 2) (Equiv.swap 1 2))]
  congr 1
  funext c
  show pp D w (toFunInvFun 1 u) c.1 c.2 = pp D w u (Equiv.swap 1 2 c.1) (Equiv.swap 1 2 c.2)
  unfold pp
  rw [hA]
  rfl


theorem subringIdentityIdentity_236 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  have e : D g = g / h * D h + h * D (g / h) := by
    have := D.leibniz (g / h) h
    rw [div_mul_cancel₀ g hh] at this
    simpa [smul_eq_mul] using this
  have e' : D (g / h) = (D g - g / h * D h) / h := by
    rw [eq_div_iff hh]
    linear_combination (-1 : F) * e
  simp only [subringIdentity]
  rw [e']
  field_simp

theorem maxIdentity_165 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hu : SubMatrixRelEqCases D u) (hU : ∀ i, w (u i) = maxCoordinateValuation w u) :
    maxWronskianRatio D w u = max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) ^ 7 ∧
      w (subringIdentity D (u 1 / u 3)) ^ 7 ≤ pairedWronskianRatio D w (toFunInvFun 1 u) := by
  have hNeInProof := hu.ne
  have hn0Impl : maxCoordinateValuation w u ≠ 0 := by rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 0)
  have hpp : ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := by
    intro i j
    simp only [pp, Valuation.map_mul, Valuation.map_pow, hU]
    rw [div_eq_iff (pow_ne_zero 2 hn0Impl), sq]
    ac_rfl
  have hx : ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i / u 3) - subringIdentity D (u j / u 3) := by
    intro i j
    rw [subringIdentityIdentity_236 D (hNeInProof i) (hNeInProof j), subringIdentityIdentity_236 D (hNeInProof i) (hNeInProof 3),
      subringIdentityIdentity_236 D (hNeInProof j) (hNeInProof 3)]
    ring
  have hx3 : subringIdentity D (u 3 / u 3) = 0 := by simp [subringIdentity, div_self (hNeInProof 3)]
  have hq : ∀ k, w (u k / u 3) = 1 := by
    intro k
    rw [Valuation.map_div, hU, hU, div_self hn0Impl]
  have hSubringIdentityIdentity_31 : ∀ k, u k / u 3 * subringIdentity D (u k / u 3) = D (u k / u 3) := by
    intro k
    have : u k / u 3 ≠ 0 := div_ne_zero (hNeInProof k) (hNeInProof 3)
    simp only [subringIdentity]
    exact mul_div_cancel₀ _ this
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have h4 := hu.eq
    rw [Fin.sum_univ_four] at h4
    field_simp [hNeInProof 3]
    linear_combination h4
  have hD0 : u 0 / u 3 * subringIdentity D (u 0 / u 3) =
      -(u 1 / u 3 * subringIdentity D (u 1 / u 3)) - u 2 / u 3 * subringIdentity D (u 2 / u 3) := by
    rw [hSubringIdentityIdentity_31, hSubringIdentityIdentity_31, hSubringIdentityIdentity_31, hsum]
    simp [Derivation.map_one_eq_zero]
  set M := max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with hM
  have hM0Impl : w (subringIdentity D (u 0 / u 3)) ≤ M := by
    have : w (subringIdentity D (u 0 / u 3)) = w (u 0 / u 3 * subringIdentity D (u 0 / u 3)) := by
      rw [Valuation.map_mul, hq, one_mul]
    rw [this, hD0]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hq, one_mul]; exact le_max_left _ _
    · rw [Valuation.map_mul, hq, one_mul]; exact le_max_right _ _
  have hMk : ∀ k, w (subringIdentity D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k
    · exact hM0Impl
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hx3, Valuation.map_zero]; exact zero_le
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine Finset.sup_le fun c _ => ?_
    rw [hpp, hx]
    exact pow_le_pow_left₀ zero_le
      (le_trans (Valuation.map_sub _ _ _) (max_le (hMk _) (hMk _))) 7
  · have h13 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
    have h23 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
    rw [hpp] at h13 h23
    rcases le_total (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with h | h
    · rw [hM, max_eq_right h]; exact h23
    · rw [hM, max_eq_left h]; exact h13
  · have hValuationLeOne : maxCoordinateValuation w (toFunInvFun 1 u) = maxCoordinateValuation w u := (univIdentityEquivEq D u w).1
    have e2 : toFunInvFun 1 u 2 = u 1 := by
      show u (Equiv.swap 1 (Fin.succ 1) 2) = u 1
      congr 1
    have e3Impl : toFunInvFun 1 u 3 = u 3 := by
      show u (Equiv.swap 1 (Fin.succ 1) 3) = u 3
      congr 1
    have hpvImpl : pp D w (toFunInvFun 1 u) 2 3 = pp D w u 1 3 := by
      simp only [pp, e2, e3Impl, hValuationLeOne]
    rw [← hpp, ← hpvImpl]
    exact le_max_right _ _

theorem subLeSubringIdentity_5 {F : Type} [Field F] (K : Type) [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h) := by
  have hValueNonneg : δ 0 = 0 := by
    have := hA.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at this
    linear_combination -this
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hA.add g (-g)
    simp only [add_neg_cancel, hValueNonneg, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
    rw [e, Valuation.map_neg]
    exact this
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hMem_25 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have key : jjImpl D δ (-g) h - jjImpl D δ g h = -((δ (-g) + δ g) * D h) / (2 * g * h) := by
    simp only [jjImpl, symbol, map_neg]
    field_simp
    ring
  rw [key, Valuation.map_div, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_mul, subringIdentity, Valuation.map_div, div_eq_mul_inv, div_eq_mul_inv]
  calc w (δ (-g) + δ g) * w (D h) * (w 2 * w g * w h)⁻¹
      ≤ (w 2 * w g) * w (D h) * (w 2 * w g * w h)⁻¹ := by
        exact mul_le_mul_left (mul_le_mul_left he _) _
    _ = w (D h) * (w h)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (mul_ne_zero hw2Impl hMem_25)]

theorem subLeMax_24 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hw2Impl : S.finsuppStrictBound (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hb : ∀ x : F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have := hφ x
    simp only [Nat.cast_ofNat] at this
    have hx' : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [Valuation.map_div, Valuation.map_mul, div_eq_mul_inv]
    calc S.finsuppStrictBound (S.δ d x - S.δ0 x - φ * D x) * (S.finsuppStrictBound 2 * S.finsuppStrictBound x)⁻¹
        ≤ (S.finsuppStrictBound 2 * S.finsuppStrictBound x) * (S.finsuppStrictBound 2 * S.finsuppStrictBound x)⁻¹ := mul_le_mul_left this _
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero hw2Impl hx')
  have key : jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * subringIdentity D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * subringIdentity D g := by
    simp only [jjImpl, symbol, subringIdentity]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb g hg)).trans (le_max_right _ _)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb h hh)).trans (le_max_left _ _)


theorem powIdentity_1021 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) :
    dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u ^ 14 := by
  have hZImpl : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u := hS.2.2.2.2.2.2.1
  rw [Arithmetic.LevelSeven.dEqAdd, dif_neg hZImpl]
  have hm : max (maxWronskianRatio D S.finsuppStrictBound u) (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k)) =
      maxWronskianRatio D S.finsuppStrictBound u := max_eq_left hJImpl
  rw [hm]

theorem subringIdentityIdentity_161 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ) (d : S.Dir) :
    S.w d (subringIdentity D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) ∧ logLeNatAbs (S.w d τ) = 0 ∧
      S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  obtain ⟨_, hlt, h1, _⟩ := hτ
  have e0 : S.finsuppStrictBound (τ ^ 2 * subringIdentity D (u 1 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul]
  rw [← e0] at hlt
  have e : τ ^ 2 * subringIdentity D (u 1 / u 3) + (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) =
      subringIdentity D (u 2 / u 3) := by ring
  have hc0 := Valuation.map_add_eq_of_lt_left S.finsuppStrictBound hlt
  rw [e] at hc0
  refine ⟨?_, ?_, hc0.trans e0⟩
  · rw [valuationMapAddEqOfLtLeftEq_2 S d hlt, Valuation.map_mul, Valuation.map_pow]
  · rw [S.size, h1]
    exact primrecSuccIdentity_162.1

theorem subringIdentityBound_13 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) :
    S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  have hu : SubMatrixRelEqCases D u := hS.2.1
  have hU := (addStrictBound_12 hS).1
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' : algebraMap K F 2 = algebraMap K F 0 := by rw [map_ofNat, map_zero]; exact h
    exact two_ne_zero ((algebraMap K F).injective h')
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  have hg : u 1 / u 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hh : u 2 / u 3 ≠ 0 := div_ne_zero (hNeInProof 2) (hNeInProof 3)
  have hc : S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have h1 : S.finsuppStrictBound (τ ^ 2 * subringIdentity D (u 1 / u 3)) = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
      rw [Valuation.map_mul, Valuation.map_pow, hτ.2.2.1, one_pow, one_mul]
    have h3 : S.finsuppStrictBound (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) <
        S.finsuppStrictBound (τ ^ 2 * subringIdentity D (u 1 / u 3)) := by
      rw [h1]; exact hτ.2.1
    have h4 := Valuation.map_add_eq_of_lt_left S.finsuppStrictBound h3
    have e : τ ^ 2 * subringIdentity D (u 1 / u 3) + (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) =
        subringIdentity D (u 2 / u 3) := by ring
    rw [e] at h4
    rw [h4, h1]
  have hep : maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 := by
    rw [(maxIdentity_165 D u S.finsuppStrictBound hu hU).1, hc, max_self]
  have hnA : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 0)
  have hk : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 0) ≤ univSup_12 D S.finsuppStrictBound S.δ0 u :=
    Finset.le_sup (f := fun k : Fin 4 => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id] at hk
  have hjk : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    unfold matrixIdentityEqToP
    rw [Valuation.map_mul, Valuation.map_pow, map_prod]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, mul_div_assoc, div_self (pow_ne_zero 4 hnA), mul_one]
  have hjj : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have h7 : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 := by
      rw [← hjk, ← hep]; exact hk.trans hJImpl
    by_contra hlt
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le' (by norm_num)))
  have hanti : ∀ g h : F, jjImpl D S.δ0 g h = -jjImpl D S.δ0 h g := by
    intro g h; unfold jjImpl symbol; ring
  have hom_neg : ∀ g : F, subringIdentity D (-g) = subringIdentity D g := by
    intro g; unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
  rw [neg_div, neg_div]
  set g := u 1 / u 3 with hgdef
  set h := u 2 / u 3 with isLocalInProof
  have d1 := subLeSubringIdentity_5 K D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h2 hg (neg_ne_zero.mpr hh)
  have d2 := subLeSubringIdentity_5 K D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h2 hh hg
  rw [hom_neg] at d1
  have e3Impl : jjImpl D S.δ0 (-g) (-h) = jjImpl D S.δ0 g h + (jjImpl D S.δ0 (-g) (-h) - jjImpl D S.δ0 g (-h)) -
      (jjImpl D S.δ0 (-h) g - jjImpl D S.δ0 h g) := by
    rw [hanti g (-h), hanti g h]; ring
  rw [e3Impl, sub_eq_add_neg]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ hjj ?_) ?_
  · exact d1.trans hc.le
  · rw [Valuation.map_neg]; exact d2

theorem subringIdentityStrictBound_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) :
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
  have hA := powLtMax hS
  have hU := (addStrictBound_12 hS).1
  have hj := subringIdentityBound_13 hS hτ hJImpl
  have hc := (subringIdentityIdentity_161 hS hτ d).2.2
  obtain ⟨hL, hu, hB, hF0, hF, -, -, -⟩ := id hS
  obtain ⟨⟨-, -, -, dvdInProof_3⟩, -⟩ := hL
  have hep := (maxIdentity_165 D u S.finsuppStrictBound hu hU).1
  rw [hc, max_self] at hep
  have ha0 : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h0 : S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
    rw [max_eq_left hJImpl, hep] at hA
    by_contra hc'
    push_neg at hc'
    have h7 := pow_le_pow_left₀ zero_le' hc' 7
    rw [pow_right_comm] at h7
    exact absurd (lt_of_le_of_lt h7 hA) (lt_irrefl _)
  have hom : ∀ x : F, subringIdentity D (-x) = subringIdentity D x := fun x => by
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have e1 : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, hom]
  have e2 : subringIdentity D (-u 2 / u 3) = subringIdentity D (u 2 / u 3) := by rw [neg_div, hom]
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hDifferentiableAtIdentity : S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) ≤
      S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 :=
    dvdInProof_3 K F D u hu S q0 q hB hF0 hF d _ _ hg hh'
  have heightLeFinrank : size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    simp only [size, e1, e2, hc, max_self]
    exact max_le hj le_rfl
  have hdiff : S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 :=
    calc _ ≤ S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 := hDifferentiableAtIdentity
      _ ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' heightLeFinrank 2) _
      _ < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 :=
        mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 ha0)) h2
  have e : prodMemF D (S.δ d) (q d) u = prodMemF D S.δ0 q0 u + (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ h0 hdiff

theorem xEqY_111 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y :=
  le_antisymm ((primrecSuccIff_42 hx hy).mpr (Or.inr ⟨hl, ho.ge⟩))
    ((primrecSuccIff_42 hy hx).mpr (Or.inr ⟨hl.symm, ho.le⟩))

theorem xLtY_15 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc y < primrecSucc x) : x < y :=
  not_le.mp fun h => by
    rcases (primrecSuccIff_42 hy hx).mp h with h | ⟨_, h⟩ <;> linarith

theorem dirLe_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  rcases (primrecSuccIff_42 hx hy).mp h with h | ⟨h, _⟩ <;> linarith

theorem valuationNeZeroIffLt_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {g h : F} (hg : g ≠ 0) (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) :
    logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hg0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((primrecSuccIff_42 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]⟩

theorem addEqSubringIdentity_9 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) (ht : 1 < S.w d τ) :
    S.w d ((u 0 + u 2) / u 3 * jjImpl D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) =
      S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ := by
  have hu : SubMatrixRelEqCases D u := hS.2.1
  have hO : ArithmeticLevelSevenCondition S.finsuppStrictBound u := hS.2.2.2.2.2.2.2
  have finiteDimensionalInProof_43 : BoundMaxOfFnData (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  obtain ⟨hU0Impl, hUdImpl, pairInProof_27⟩ := addStrictBound_12 hS
  obtain ⟨hct, hlt, hc0⟩ := subringIdentityIdentity_161 hS hτ d
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hZeroLtIffIdentity_3 : 0 < S.w d (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have hZeroLtIffIdentity_7 : 0 < S.finsuppStrictBound (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h13 : S.w d (u 1 / u 3) = 1 := by
    rw [Valuation.map_div, hUdImpl d 1, hUdImpl d 3, div_self]
    rw [← hUdImpl d 3]; exact hZeroLtIffIdentity_3.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 2) / u 3 := ⟨_, rfl⟩
  rw [← hb]
  have hb0Impl : b ≠ 0 := by rw [hb]; exact div_ne_zero (hu.off 0 2 (by decide)) hu3
  have hbeqImpl : b = -(u 1 / u 3) - 1 := by
    rw [hb, show u 0 + u 2 = -u 1 - u 3 by linear_combination hsum, sub_div, neg_div,
      div_self hu3]
  have h1b : 1 + b = -u 1 / u 3 := by rw [hbeqImpl, neg_div]; ring
  have hDb : D b = -(u 1 / u 3 * subringIdentity D (u 1 / u 3)) := by
    rw [hbeqImpl, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero, subringIdentity,
      mul_div_cancel₀ _ (div_ne_zero hu1 hu3)]
  have hAddEqSubringIdentity : S.w d (D b) = S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [hDb, Valuation.map_neg, Valuation.map_mul, h13, one_mul]
  have hAddIdentity_389 : S.w d (1 + b) = 1 := by
    rw [h1b, neg_div, Valuation.map_neg, h13]
  have hbv : S.w d b < 1 := by
    rw [hb, Valuation.map_div, div_lt_one₀ hZeroLtIffIdentity_3, hUdImpl d 3, ← hUdImpl d 2]
    exact pairInProof_27 d 0 2
  have hByIdentity_755 : logLeNatAbs (S.w d b) < 0 := by
    rw [S.size]
    have h0 : S.finsuppStrictBound b < S.finsuppStrictBound 1 := by
      rw [Valuation.map_one, hb, Valuation.map_div, div_lt_one₀ hZeroLtIffIdentity_7, hU0Impl 3]
      exact hO 0 2
    have := valuationNeZeroIffLt_3 S hb0Impl h0
    rwa [Valuation.map_one, primrecSuccIdentity_162.1] at this
  have memComplSingletonIff : S.finsuppStrictBound 2 < S.finsuppStrictBound 1 := by
    rw [Valuation.map_one]; simpa using S.small
  have h2InProof_3 : S.w d 2 < 1 := by
    simpa using valuationNeZeroIffLt_5 S d memComplSingletonIff
  have hLogEqBy_38 : logLeNatAbs (S.w d 2) < 0 := by
    rw [S.size]
    have := valuationNeZeroIffLt_3 S ofMulPow_2 memComplSingletonIff
    rwa [Valuation.map_one, primrecSuccIdentity_162.1] at this
  have ha0 : subringIdentity D (u 1 / u 3) ≠ 0 := hτ.1
  have hx0 : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have ht0Impl : S.w d τ ≠ 0 := (lt_trans zero_lt_one ht).ne'
  have hPrimrecSuccEqZero_12 : primrecSucc (S.w d τ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have : S.w d τ ≤ 1 := (primrecSuccIff_42 ht0Impl one_ne_zero).mpr
      (Or.inr ⟨by rw [hlt, primrecSuccIdentity_162.1], by rw [primrecSuccIdentity_162.2]; exact hc⟩)
    exact absurd ht (not_lt.mpr this)
  have hU : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have hSubringIdentityEqLeMaxOfLeRight : subringIdentity D (-u 2 / u 3) = subringIdentity D (u 2 / u 3) := by
    simp only [subringIdentity, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hom1 : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by
    simp only [subringIdentity, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hSubringIdentityIdentity_60 : S.w d (subringIdentity D (-u 2 / u 3)) = S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) := by rw [hSubringIdentityEqLeMaxOfLeRight, hct]
  have hSubringIdentityDistinct_4 : S.w d (subringIdentity D (-u 2 / u 3)) ≠ 0 := by
    rw [hSubringIdentityIdentity_60]; exact mul_ne_zero (pow_ne_zero 2 ht0Impl) hx0
  have hLLeU : logLeNatAbs (S.w d (subringIdentity D (-u 2 / u 3))) = logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [hSubringIdentityIdentity_60, (mulEqPrimrecSucc_14 (pow_ne_zero 2 ht0Impl) hx0).1, (powEqPrimrecSucc_4 ht0Impl 2).1, hlt]; ring
  have hAlgebraMapNeMapNeZero : S.w d b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb0Impl
  have hValuationDistinct_57 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr ofMulPow_2
  have logHeightInProof_12 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) finiteDimensionalInProof_43 (-u 2 / u 3) b 1
    hU hb0Impl one_ne_zero
  have hE := logHeightInProof_12.2.2.2 hbv.le hAddIdentity_389
  have hobImpl : D b = b * subringIdentity D b := by rw [subringIdentity, mul_div_cancel₀ _ hb0Impl]
  have hX : b ^ 2 * (q d b / b ^ 2) = q d b := mul_div_cancel₀ _ (pow_ne_zero 2 hb0Impl)
  have hidImpl : (b * jjImpl D (S.δ d) (-u 2 / u 3) b) ^ 2 =
      -(subringIdentity D (-u 2 / u 3) * D b) +
      ((1 + b) ^ 2 * natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1 + b) + -((1 + b) ^ 2
          * natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) b -
          b * subringIdentity D (-u 2 / u 3) * (subringIdentity D b - subringIdentity D (-u 2 / u 3))) + b * subringIdentity D (-u 2 / u 3) ^ 2 +
              -(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2) +
        -(q d b * subringIdentity D (-u 2 / u 3) ^ 2) + -(b * subringIdentity D (-u 2 / u 3) * D b)) := by
    simp only [natDegreeIdentity]
    linear_combination (subringIdentity D (-u 2 / u 3) + q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * (D b + b
        * subringIdentity D b) +
      b * subringIdentity D (-u 2 / u 3)) * hobImpl - subringIdentity D (-u 2 / u 3) ^ 2 * hX
  have hM : S.w d (-(subringIdentity D (-u 2 / u 3) * D b)) = S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, hSubringIdentityIdentity_60, hAddEqSubringIdentity]
  have hT0Impl : S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) * S.w d (subringIdentity D (u 1 / u 3))
      ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0Impl) hx0) hx0
  have hSubmoduleLeH : logLeNatAbs (S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) * S.w d (subringIdentity D (u 1 / u 3))) = 2
      * logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [(mulEqPrimrecSucc_14 (mul_ne_zero (pow_ne_zero 2 ht0Impl) hx0) hx0).1,
      (mulEqPrimrecSucc_14 (pow_ne_zero 2 ht0Impl) hx0).1, (powEqPrimrecSucc_4 ht0Impl 2).1, hlt]
    ring
  have isOpenInProof_32 : primrecSucc (S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) * S.w d (subringIdentity D (u 1 / u 3))) = 2
      * primrecSucc (S.w d τ) + 2 * primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [(mulEqPrimrecSucc_14 (mul_ne_zero (pow_ne_zero 2 ht0Impl) hx0) hx0).2,
      (mulEqPrimrecSucc_14 (pow_ne_zero 2 ht0Impl) hx0).2, (powEqPrimrecSucc_4 ht0Impl 2).2]
    push_cast; ring
  have hx2 : S.w d (subringIdentity D (u 1 / u 3)) ^ 2 < S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    refine xLtY_15 (pow_ne_zero 2 hx0) hT0Impl ?_ ?_
    · rw [hSubmoduleLeH, (powEqPrimrecSucc_4 hx0 2).1]; push_cast; ring
    · rw [isOpenInProof_32, (powEqPrimrecSucc_4 hx0 2).2]; push_cast; omega
  have hNatDegreeEqPolynomial : S.w d (prodMemF D (S.δ d) (q d) u) < S.w d (subringIdentity D (u 1 / u 3)) ^ 2 := by
    have h := subringIdentityStrictBound_4 hS hτ hJImpl d
    rw [← Valuation.map_pow] at h
    have h' := valuationNeZeroIffLt_5 S d h
    rwa [Valuation.map_pow] at h'
  have hAddIdentity_263 : natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1 + b) = prodMemF D (S.δ d) (q d) u := by
    rw [h1b]; simp only [prodMemF, natDegreeIdentity, jjImpl, symbol]; ring
  have ta : S.w d ((1 + b) ^ 2 * natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1 + b)) < S.w d τ ^ 2
      * S.w d (subringIdentity D (u 1 / u 3)) * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, hAddIdentity_389, one_pow, one_mul, hAddIdentity_263]
    exact lt_trans hNatDegreeEqPolynomial hx2
  have hJdImpl : S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1 + b)) = 0 ∨
      logLeNatAbs (S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1 + b))) ≤ logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    by_cases hz : jjImpl D (S.δ d) (-u 2 / u 3) (1 + b) = 0
    · left; rw [hz, Valuation.map_zero]
    right
    rw [S.size, S.size]
    have hle : S.finsuppStrictBound (jjImpl D (S.δ d) (-u 2 / u 3) (1 + b)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
      rw [h1b]
      have e1 : jjImpl D (S.δ d) (-u 2 / u 3) (-u 1 / u 3) =
          -jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) := by
        simp only [jjImpl, symbol]; ring
      rw [e1, Valuation.map_neg]
      have hc := subLeMax_24 S d ofMulPow_2 (div_ne_zero (neg_ne_zero.mpr hu1) hu3) hU
      rw [hom1, hSubringIdentityEqLeMaxOfLeRight, hc0, max_self] at hc
      have hj := subringIdentityBound_13 hS hτ hJImpl
      rw [← sub_add_cancel (jjImpl D (S.δ d) (-u 1 / u 3) (-u 2 / u 3))
        (jjImpl D S.δ0 (-u 1 / u 3) (-u 2 / u 3))]
      exact Valuation.map_add_le _ hc hj
    exact dirLe_2 ((Valuation.ne_zero_iff _).mpr hz)
      ((Valuation.ne_zero_iff _).mpr ha0) hle
  have tb : S.w d (-((1 + b) ^ 2 * natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * natDegreeIdentity D (S.δ d) (q d) (-u 2 / u 3) b -
          b * subringIdentity D (-u 2 / u 3) * (subringIdentity D b - subringIdentity D (-u 2 / u 3)))) < S.w d τ ^ 2
              * S.w d (subringIdentity D (u 1 / u 3)) * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt hE ?_
    have hm0 : max (S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (subringIdentity D (-u 2 / u 3))) ≠ 0 :=
      (lt_of_lt_of_le (zero_lt_iff.mpr hSubringIdentityDistinct_4) (le_max_right _ _)).ne'
    have hlm : logLeNatAbs (max (S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (subringIdentity D (-u 2 / u 3))))
        ≤ logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
      rcases le_total (S.w d (jjImpl D (S.δ d) (-u 2 / u 3) (1 + b)))
          (S.w d (subringIdentity D (-u 2 / u 3))) with h | h
      · rw [max_eq_right h, hLLeU]
      · rw [max_eq_left h]
        rcases hJdImpl with h' | h'
        · rw [h'] at h; exact absurd (le_antisymm h zero_le) hSubringIdentityDistinct_4
        · exact h'
    apply xLtY_14 hT0Impl
    rw [(mulEqPrimrecSucc_14 (mul_ne_zero hValuationDistinct_57 hm0) hSubringIdentityDistinct_4).1, (mulEqPrimrecSucc_14 hValuationDistinct_57 hm0).1, hLLeU, hSubmoduleLeH]
    linarith
  have algebraMapIdentity_3 : S.w d (b * subringIdentity D (-u 2 / u 3) ^ 2) < S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply xLtY_14 hT0Impl
    rw [(mulEqPrimrecSucc_14 hAlgebraMapNeMapNeZero (pow_ne_zero 2 hSubringIdentityDistinct_4)).1, (powEqPrimrecSucc_4 hSubringIdentityDistinct_4 2).1, hLLeU, hSubmoduleLeH]
    push_cast; linarith
  have aevalLeMul : S.w d (-(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2)) < S.w d τ ^ 2
      * S.w d (subringIdentity D (u 1 / u 3)) * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, hAddEqSubringIdentity]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hx2
    rw [Valuation.map_div, Valuation.map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hU)))).mpr
      (finiteDimensionalInProof_43.bound _)
  have mapMulMulNeZeroEq : S.w d (-(q d b * subringIdentity D (-u 2 / u 3) ^ 2)) < S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
    refine lt_of_le_of_lt (mul_le_mul' (finiteDimensionalInProof_43.bound b) le_rfl) ?_
    apply xLtY_14 hT0Impl
    rw [(mulEqPrimrecSucc_14 (pow_ne_zero 2 hAlgebraMapNeMapNeZero) (pow_ne_zero 2 hSubringIdentityDistinct_4)).1, (powEqPrimrecSucc_4 hAlgebraMapNeMapNeZero 2).1,
      (powEqPrimrecSucc_4 hSubringIdentityDistinct_4 2).1, hLLeU, hSubmoduleLeH]
    push_cast; linarith
  have aevalMemSubmodule_2 : S.w d (-(b * subringIdentity D (-u 2 / u 3) * D b)) < S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, hAddEqSubringIdentity]
    apply xLtY_14 hT0Impl
    rw [(mulEqPrimrecSucc_14 (mul_ne_zero hAlgebraMapNeMapNeZero hSubringIdentityDistinct_4) hx0).1, (mulEqPrimrecSucc_14 hAlgebraMapNeMapNeZero hSubringIdentityDistinct_4).1, hLLeU, hSubmoduleLeH]
    linarith
  have hR := Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ta tb) algebraMapIdentity_3) aevalLeMul) mapMulMulNeZeroEq) aevalMemSubmodule_2
  rw [← hM] at hR
  have hsq : S.w d (b * jjImpl D (S.δ d) (-u 2 / u 3) b) ^ 2 = S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))
      * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [← Valuation.map_pow, hidImpl, Valuation.map_add_eq_of_lt_left _ hR, hM]
  have hbj0 : S.w d (b * jjImpl D (S.δ d) (-u 2 / u 3) b) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact hT0Impl hsq.symm
  have hMatrixEqLtOfLeOfLt : S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hx0 ht0Impl
  have hbj : S.w d (b * jjImpl D (S.δ d) (-u 2 / u 3) b) = S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ := by
    have hl := congrArg logLeNatAbs hsq
    have ho := congrArg primrecSucc hsq
    rw [(powEqPrimrecSucc_4 hbj0 2).1, hSubmoduleLeH] at hl
    rw [(powEqPrimrecSucc_4 hbj0 2).2, isOpenInProof_32] at ho
    refine xEqY_111 hbj0 hMatrixEqLtOfLeOfLt ?_ ?_
    · rw [(mulEqPrimrecSucc_14 hx0 ht0Impl).1, hlt]; push_cast at hl; linarith
    · rw [(mulEqPrimrecSucc_14 hx0 ht0Impl).2]; push_cast at ho; omega
  have hneg := subLeSubringIdentity_5 K D (S.w d) (S.δ d) (S.ap d) ofMulPow_2 (div_ne_zero hu2 hu3) hb0Impl
  rw [← neg_div] at hneg
  have finsuppSingle_53 : S.w d (b * (jjImpl D (S.δ d) (-u 2 / u 3) b - jjImpl D (S.δ d) (u 2 / u 3) b)) <
      S.w d (b * jjImpl D (S.δ d) (-u 2 / u 3) b) := by
    rw [hbj, Valuation.map_mul]
    calc S.w d b * S.w d (jjImpl D (S.δ d) (-u 2 / u 3) b - jjImpl D (S.δ d) (u 2 / u 3) b)
        ≤ S.w d b * S.w d (subringIdentity D b) := mul_le_mul' le_rfl hneg
      _ = S.w d (subringIdentity D (u 1 / u 3)) := by rw [← Valuation.map_mul, ← hobImpl, hAddEqSubringIdentity]
      _ < S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ := xLtY_15 hx0 hMatrixEqLtOfLeOfLt
          (by rw [(mulEqPrimrecSucc_14 hx0 ht0Impl).1, hlt, add_zero])
          (by rw [(mulEqPrimrecSucc_14 hx0 ht0Impl).2]; omega)
  have e2 : b * jjImpl D (S.δ d) (u 2 / u 3) b = b * jjImpl D (S.δ d) (-u 2 / u 3) b -
      b * (jjImpl D (S.δ d) (-u 2 / u 3) b - jjImpl D (S.δ d) (u 2 / u 3) b) := by ring
  rw [e2, Valuation.map_sub_eq_of_lt_left _ finsuppSingle_53, hbj]

theorem maxNonnegativeEqPow_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) (d : S.Dir) (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 1 u) < maxWronskianRatio D (S.w d) u) :
    maxNonnegative D (S.w d) (S.δ d) (toFunInvFun 1 u) =
      S.w d ((u 0 + u 2) / u 3 * jjImpl D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 ∧
      smallerPairValuationRatio (S.w d) (toFunInvFun 1 u) = 1 := by
  have hu : SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨-, hU, hP⟩ := addStrictBound_12 hS
  have hU' := hU d
  obtain ⟨hnA, hep⟩ := univIdentityEquivEq D u (S.w d)
  have e0 : toFunInvFun 1 u 0 = u 0 := rfl
  have e1 : toFunInvFun 1 u 1 = u 2 := rfl
  have e2 : toFunInvFun 1 u 2 = u 1 := rfl
  have e3Impl : toFunInvFun 1 u 3 = u 3 := rfl
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hN : maxCoordinateValuation (S.w d) u ≠ 0 := by rw [← hU' 0]; exact (Valuation.ne_zero_iff _).mpr h0
  have argumentInProof_6 : CondSuccCondition D (S.w d) (toFunInvFun 1 u) := by
    refine ⟨hep ▸ hd, ?_, ?_⟩
    · rw [e0, e1]; exact hP d 0 2
    · rw [e0, e1, e3Impl, hU' 3, ← hU' 2]; exact hP d 0 2
  constructor
  · rw [Arithmetic.LevelSeven.maxNonnegative, if_pos argumentInProof_6, hnA, ← hU' 3, ← Valuation.map_pow (S.w d) (u 3) 3,
      ← Valuation.map_mul (S.w d)]
    have hA : (∏ i, toFunInvFun 1 u i) * nonnegativeMaxNonnegative D (S.δ d) (toFunInvFun 1 u) ^ 7 * u 3 ^ 3 =
        ((u 0 + u 2) / u 3 * jjImpl D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 *
          (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) := by
      simp only [nonnegativeMaxNonnegative, Fin.prod_univ_four, e0, e1, e2, e3Impl]
      field_simp
    have honeImpl : S.w d (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) = 1 := by
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hU' 0, hU' 1, hU' 3, hU' 2, ← pow_two, ← pow_add,
        div_self (pow_ne_zero _ hN)]
    rw [hA, Valuation.map_mul, honeImpl, mul_one, Valuation.map_pow]
  · rw [smallerPairValuationRatio, hnA, e0, e1, e2, e3Impl, hU' 0, hU' 1, hU' 2, hU' 3, max_self, min_self, div_self hN]

theorem valuationIdentityLePrimrecSucc_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 1 u) < maxWronskianRatio D (S.w d) u) :
    valuationIdentity_5 u S d ≤ 14 * primrecSucc (maxWronskianRatio D (S.w d) u) + 56 * lamIdentityBlockSize S τ d := by
  have hu : SubMatrixRelEqCases D u := hS.2.1
  have h2InProof_3 : S.w d 2 < 1 := by
    have h := valuationNeZeroIffLt_5 S d (g := (2 : F)) (h := 1) (by simpa using S.small)
    simpa using h
  have finiteDimensionalInProof_43 : BoundMaxOfFnData (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  have hsy := hS.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) finiteDimensionalInProof_43
  have hEquivSwapIdentity := hS.1.2.1 K F D (toFunInvFun 1 u) (equivSwap_3 hu) (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) finiteDimensionalInProof_43
  obtain ⟨_, hEquivIdentity_6⟩ := univIdentityEquivEq D u (S.w d)
  have hCardLeR : dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (toFunInvFun 1 u) := by
    rw [← hsy.2.1 (Equiv.swap (1 : Fin 4) 2)]
    exact hEquivSwapIdentity.2.2 (by rw [hEquivIdentity_6]; exact hd)
  obtain ⟨hU0Impl, hUdImpl, -⟩ := addStrictBound_12 hS
  obtain ⟨hc', hlt, hc0⟩ := subringIdentityIdentity_161 hS hτ d
  have hxd : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have ht : 1 < S.w d τ := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨he, hn⟩ := maxIdentity_165 D u (S.w d) hu (hUdImpl d)
    have hle : maxWronskianRatio D (S.w d) u ≤ pairedWronskianRatio D (S.w d) (toFunInvFun 1 u) := by
      rw [he]
      refine le_trans (le_of_eq ?_) hn
      congr 1
      apply max_eq_left
      rw [hc']
      calc S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) ≤ 1 * S.w d (subringIdentity D (u 1 / u 3)) :=
            mul_le_mul_left (pow_le_one' hc 2) _
        _ = _ := one_mul _
    exact absurd hd (not_lt.mpr hle)
  have htd : S.w d τ ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hSymbol : maxWronskianRatio D (S.w d) u = (S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))) ^ 7 := by
    rw [(maxIdentity_165 D u (S.w d) hu (hUdImpl d)).1, hc']
    congr 1
    exact max_eq_right (le_mul_of_one_le_left' (one_le_pow_of_one_le' ht.le 2))
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 := by
    rw [(maxIdentity_165 D u S.finsuppStrictBound hu hU0Impl).1, hc0, max_self]
  have hcont := hS.1.2.2.1 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d
  have hRrNonneg := powIdentity_1021 hS hJImpl
  obtain ⟨hjs, hscImpl⟩ := maxNonnegativeEqPow_4 hS d hd
  have polynomialPadicAlgCl_2 := addEqSubringIdentity_9 hS hτ hJImpl d ht
  have hC : (smallerPairValuationRatio (S.w d) (toFunInvFun 1 u) * maxWronskianRatio D (S.w d) (toFunInvFun 1 u)) ^ 6 *
      maxNonnegative D (S.w d) (S.δ d) (toFunInvFun 1 u) ^ 8 ≤ dEqAdd D (S.w d) (S.δ d) u := by
    rw [hCardLeR]
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_max_of_le_right (le_max_left _ _)
  rw [hscImpl, one_mul, hEquivIdentity_6, hSymbol, hjs, polynomialPadicAlgCl_2] at hC
  have hA : S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ htd) hxd
  have hB : S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hxd htd
  have tailInProof_6 : (S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))) ^ 7 ≠ 0 := pow_ne_zero _ hA
  have sumFinsuppEquivProdFinsuppInProof_2 : (S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ) ^ 7 ≠ 0 := pow_ne_zero _ hB
  have hCm := mulEqPrimrecSucc_14 (pow_ne_zero 6 tailInProof_6) (pow_ne_zero 8 sumFinsuppEquivProdFinsuppInProof_2)
  have hPowLeA_2 := powEqPrimrecSucc_4 tailInProof_6 6
  have sumFinsuppEquivProdFinsuppInProof_3 := powEqPrimrecSucc_4 sumFinsuppEquivProdFinsuppInProof_2 8
  have hA' := powEqPrimrecSucc_4 hA 7
  have hB' := powEqPrimrecSucc_4 hB 7
  have isCoprimeAlgebraMap_2 := mulEqPrimrecSucc_14 (pow_ne_zero 2 htd) hxd
  have hMatrixBound_2 := mulEqPrimrecSucc_14 hxd htd
  have ht2Impl := powEqPrimrecSucc_4 htd 2
  have hAevalDistinct_5 : dEqAdd D (S.w d) (S.δ d) u ≠ 0 := hsy.1
  have hx0 : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hSubringIdentityIdentity_19 : logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = 98 * logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    rw [hcont, hRrNonneg, hValueNeZero_27, ← pow_mul, (powEqPrimrecSucc_4 hx0 _).1, S.size]
    push_cast; ring
  have subgroupZMod_3 := primrecSuccBound_25 (mul_ne_zero (pow_ne_zero 6 tailInProof_6) (pow_ne_zero 8 sumFinsuppEquivProdFinsuppInProof_2)) hAevalDistinct_5 hC (by
    rw [hSubringIdentityIdentity_19, hCm.1, hPowLeA_2.1, sumFinsuppEquivProdFinsuppInProof_3.1, hA'.1, hB'.1, isCoprimeAlgebraMap_2.1, hMatrixBound_2.1, ht2Impl.1, hlt]
    push_cast; ring)
  rw [hCm.2, hPowLeA_2.2, sumFinsuppEquivProdFinsuppInProof_3.2, hA'.2, hB'.2, isCoprimeAlgebraMap_2.2, hMatrixBound_2.2, ht2Impl.2] at subgroupZMod_3
  have hPrimrecSuccEqZero_12 : primrecSucc (S.w d τ) < 0 := by
    have h1 := primrecSuccBound_25 one_ne_zero htd ht.le (by rw [primrecSuccIdentity_162.1, hlt])
    rw [primrecSuccIdentity_162.2] at h1
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : S.w d τ ≤ 1 := (primrecSuccIff_42 htd one_ne_zero).mpr
        (Or.inr ⟨by rw [hlt, primrecSuccIdentity_162.1], by rw [primrecSuccIdentity_162.2, h1]⟩)
      exact absurd ht (not_lt.mpr this)
  have ht1Impl : S.w d (τ + 1) = S.w d τ :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact ht)
  have hk : lamIdentityBlockSize S τ d = -primrecSucc (S.w d τ) := by
    unfold lamIdentityBlockSize
    rw [ht1Impl]
    omega
  have equationInProof : valuationIdentity_5 u S d = primrecSucc (dEqAdd D (S.w d) (S.δ d) u) := rfl
  rw [equationInProof, hk, hSymbol, (powEqPrimrecSucc_4 hA 7).2, isCoprimeAlgebraMap_2.2, ht2Impl.2]
  push_cast at subgroupZMod_3 ⊢
  linarith

theorem primrecSuccIff_41 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  rw [← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff

theorem mulEqPrimrecSucc_6 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  exact ⟨rfl, neg_add _ _⟩

theorem primrecSuccIdentity_25 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  have := mulEqPrimrecSucc_6 h h
  rw [one_mul] at this
  constructor <;> linarith [this.1, this.2]

theorem powEqPrimrecSucc_9 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    logLeNatAbs (x ^ n) = n * logLeNatAbs x ∧ primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simpa using primrecSuccIdentity_25
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := mulEqPrimrecSucc_6 (pow_ne_zero n hx) hx
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem xLtY_9 {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  · refine lt_of_not_ge fun hyx => ?_
    rcases (primrecSuccIff_41 hy hx).mp hyx with h' | ⟨h', _⟩ <;> linarith

theorem ltOfLeOfLtZeroLeLt {x y : Γ} (hx : x ≠ 0) (hxo : primrecSucc x = 0) (hyo : primrecSucc y = 0) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases (primrecSuccIff_41 hx hy).mp h.le with h' | ⟨h', _⟩
  · exact h'
  · exact absurd h (not_lt.mpr ((primrecSuccIff_41 hy hx).mpr (Or.inr ⟨h'.symm, by omega⟩)))

theorem primrecSuccBound_4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (h : x ≤ y) :
    primrecSucc y ≤ primrecSucc x := by
  rcases (primrecSuccIff_41 hx hy).mp h with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem valuationNeZeroIffLt_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have distInProof_13 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr distInProof_13
  apply xLtY_9 distInProof_13
  rw [S.size d x, S.size d y]
  exact ltOfLeOfLtZeroLeLt ((Valuation.ne_zero_iff _).mpr hx) (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) h

theorem subAddCancelValuationEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {x y : F} (h : S.finsuppStrictBound (x - y) < S.finsuppStrictBound y) (d : S.Dir) : S.w d x = S.w d y := by
  have h' := valuationNeZeroIffLt_2 S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := Valuation.map_add_eq_of_lt_right _ h'

theorem existsMemEqSupUnivEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {u : Fin 4 → F} (hO : ArithmeticLevelSevenCondition S.finsuppStrictBound u) :
    (∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) ∧ ∀ d i, S.w d (u i) = S.w d (u 3) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
  have hj' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u j) := hj
  have h1 : ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro i
    have h : S.finsuppStrictBound (u i - -u j) < S.finsuppStrictBound (-u j) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hj']; exact hO i j
    rw [Valuation.map_eq_of_sub_lt S.finsuppStrictBound h, Valuation.map_neg, hj']
  refine ⟨h1, fun d i => ?_⟩
  have h : S.finsuppStrictBound (u i - -u 3) < S.finsuppStrictBound (-u 3) := by
    rw [sub_neg_eq_add, Valuation.map_neg, h1 3]; exact hO i 3
  rw [subAddCancelValuationEq S h d, Valuation.map_neg]

theorem cIdentity_52 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ)
    (h : ∀ i, w (u i) = c) : maxCoordinateValuation w u = c := by
  show Finset.univ.sup (fun i => w (u i)) = c
  rw [show (fun i => w (u i)) = fun _ => c from funext h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem levelSeven_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : LevelSeven.SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem levelSevenEqSubringIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ) (hc : c ≠ 0) (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    LevelSeven.pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := by
  unfold LevelSeven.pp
  rw [cIdentity_52 w u c h, map_mul, map_mul, map_pow, h i, h j, ← sq, mul_div_right_comm,
    div_self (pow_ne_zero 2 hc), one_mul]

theorem levelSevenIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hn : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u) :
    LevelSeven.maxWronskianRatio D w (u ∘ σ) = LevelSeven.maxWronskianRatio D w u := by
  have hp : ∀ i j, LevelSeven.pp D w (u ∘ σ) i j = LevelSeven.pp D w u (σ i) (σ j) := by
    intro i j; unfold LevelSeven.pp; rw [hn]; rfl
  unfold LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem subringIdentityIdentity_172 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  rw [h]
  field_simp
  ring

theorem levelSevenEqSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {τ : F} (hu : LevelSeven.SubMatrixRelEqCases D u)
    (inlInr : ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (hτ : SubringIdentityCondition u S τ) :
    LevelSeven.maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 := by
  have hnA : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← inlInr 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hg : ∀ k, S.finsuppStrictBound (u k / u 3) = 1 := fun k => by rw [map_div₀, inlInr k, inlInr 3, div_self hnA]
  have hom : ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) = S.finsuppStrictBound (D (u k / u 3)) := fun k => by
    unfold subringIdentity; rw [map_div₀, hg k, div_one]
  have hc : S.finsuppStrictBound (subringIdentity D (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have h := hτ.2.1
    have e : subringIdentity D (u 2 / u 3) =
        (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) + τ ^ 2 * subringIdentity D (u 1 / u 3) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hsum : D (u 0 / u 3) = -(D (u 1 / u 3) + D (u 2 / u 3)) := by
    have h3 := hu.ne 3
    have e : u 0 / u 3 = -1 - u 1 / u 3 - u 2 / u 3 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
    ring
  have hb : ∀ k, S.finsuppStrictBound (subringIdentity D (u k / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · show S.finsuppStrictBound (subringIdentity D (u 0 / u 3)) ≤ _
      rw [hom 0, hsum, Valuation.map_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [← hom 1]
      · rw [← hom 2]; exact hc
    · exact le_rfl
    · exact hc
    · show S.finsuppStrictBound (subringIdentity D (u 3 / u 3)) ≤ _
      rw [div_self (hu.ne 3)]
      unfold subringIdentity
      rw [Derivation.map_one_eq_zero, zero_div, Valuation.map_zero]
      exact zero_le
  have hle : LevelSeven.pp D S.finsuppStrictBound u 1 3 ≤ LevelSeven.maxWronskianRatio D S.finsuppStrictBound u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (1, 3))
  rw [levelSevenEqSubringIdentity_2 D S.finsuppStrictBound u _ hnA inlInr] at hle
  refine le_antisymm ?_ hle
  unfold LevelSeven.maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  show LevelSeven.pp D S.finsuppStrictBound u c.1 c.2 ≤ _
  rw [levelSevenEqSubringIdentity_2 D S.finsuppStrictBound u _ hnA inlInr]
  refine pow_le_pow_left' ?_ 7
  rw [← div_div_div_cancel_right₀ (hu.ne 3) (u c.1) (u c.2),
    subringIdentityIdentity_172 D (div_ne_zero (hu.ne _) (hu.ne 3)) (div_ne_zero (hu.ne _) (hu.ne 3)),
    sub_eq_add_neg]
  exact (Valuation.map_add _ _ _).trans (max_le (hb _) (by rw [Valuation.map_neg]; exact hb _))

namespace valuationIdentityLePrimrecSucc_3

theorem dirLe {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  rcases (primrecSuccIff_41 hx hy).mp h with h' | ⟨h', _⟩
  · exact h'.le
  · exact h'.le

theorem levelSevenLeSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {τ : F} (hu : LevelSeven.SubMatrixRelEqCases D u)
    (inlInr : ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (hNdImpl : ∀ d i, S.w d (u i) = S.w d (u 3))
    (hτ : SubringIdentityCondition u S τ) (d : S.Dir) (hNeInProof : LevelSeven.maxWronskianRatio D (S.w d) u ≠ 0) :
    logLeNatAbs (LevelSeven.maxWronskianRatio D (S.w d) u) ≤ 7 * logLeNatAbs (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) := by
  have hValuationDistinct_45 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hnA : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← inlInr 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
  have he : LevelSeven.maxWronskianRatio D (S.w d) u = S.w d (subringIdentity D (u c.1 / u c.2)) ^ 7 := by
    rw [← levelSevenEqSubringIdentity_2 D (S.w d) u _ hValuationDistinct_45 (hNdImpl d)]; exact hc
  have hom : subringIdentity D (u c.1 / u c.2) ≠ 0 := by
    intro h; rw [he, h, Valuation.map_zero, zero_pow (by norm_num)] at hNeInProof; exact hNeInProof rfl
  have hw0 : S.finsuppStrictBound (subringIdentity D (u c.1 / u c.2)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have ha0 : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hle : S.finsuppStrictBound (subringIdentity D (u c.1 / u c.2)) ^ 7 ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 7 := by
    rw [← levelSevenEqSubringIdentity_2 D S.finsuppStrictBound u _ hnA inlInr, ← levelSevenEqSubringIdentity hu inlInr hτ]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ c)
  have h7 := dirLe (pow_ne_zero 7 hw0) (pow_ne_zero 7 ha0) hle
  rw [(powEqPrimrecSucc_9 hw0 7).1, (powEqPrimrecSucc_9 ha0 7).1] at h7
  rw [he, (powEqPrimrecSucc_9 ((Valuation.ne_zero_iff _).mpr hom) 7).1, S.size d]
  exact_mod_cast h7

theorem subringIdentityIdentity_202 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ) (d : S.Dir)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) < maxWronskianRatio D (S.w d) u) :
    S.w d (τ + 1) < 1 ∧
      S.w d (subringIdentity D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) := by
  obtain ⟨inlInr, hNdImpl⟩ := existsMemEqSupUnivEq_3 S hS.2.2.2.2.2.2.2
  have hu : LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  have hValuationDistinct_45 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have fderivInProof_24 : S.finsuppStrictBound ((τ - 1) - (τ + 1)) < S.finsuppStrictBound (τ + 1) := by
    rw [hτ.2.2.2, show (τ - 1) - (τ + 1) = -(2 : F) by ring, Valuation.map_neg]
    have := S.small
    simpa using this
  have hInrIdentity_2 : S.w d (τ - 1) = S.w d (τ + 1) := subAddCancelValuationEq S fderivInProof_24 d
  have hom : subringIdentity D (u 2 / u 1) =
      (τ + 1) * (τ - 1) * subringIdentity D (u 1 / u 3) + (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) := by
    rw [← div_div_div_cancel_right₀ (hu.ne 3) (u 2) (u 1),
      subringIdentityIdentity_172 D (div_ne_zero (hu.ne 2) (hu.ne 3)) (div_ne_zero (hu.ne 1) (hu.ne 3))]
    ring
  have hE : S.w d (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) <
      S.w d ((τ + 1) * (τ - 1) * subringIdentity D (u 1 / u 3)) := by
    have h0 : S.finsuppStrictBound (subringIdentity D (u 2 / u 3) - τ ^ 2 * subringIdentity D (u 1 / u 3)) <
        S.finsuppStrictBound ((τ + 1) * (τ - 1) * subringIdentity D (u 1 / u 3)) := by
      rw [map_mul, map_mul, Valuation.map_eq_of_sub_lt _ fderivInProof_24, hτ.2.2.2, one_mul, one_mul]
      exact hτ.2.1
    exact valuationNeZeroIffLt_2 S h0 d
  have hsecImpl : S.w d (subringIdentity D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [hom, Valuation.map_add_eq_of_lt_left _ hE, map_mul, map_mul, hInrIdentity_2, sq]
  refine ⟨?_, hsecImpl⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hτ1 : S.w d (τ + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have ha : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hAddEqSize : logLeNatAbs (S.w d (τ + 1)) = 0 := by rw [S.size, hτ.2.2.2]; exact primrecSuccIdentity_25.1
  have hPrimrecSuccIdentity_4 : primrecSucc (S.w d (τ + 1)) ≤ 0 := by
    have := primrecSuccBound_4 one_ne_zero hτ1 (by rw [hAddEqSize, primrecSuccIdentity_25.1]) hlt
    rwa [primrecSuccIdentity_25.2] at this
  have hPrimrecSuccEqBy_5 : primrecSucc (S.w d (τ + 1)) ≤ min 0 (primrecSucc (S.w d τ)) := by
    refine le_min hPrimrecSuccIdentity_4 ?_
    by_cases hneg : primrecSucc (S.w d τ) < 0
    · have inlInProof_57 : S.w d τ ≠ 0 := by intro h; rw [h] at hneg; simp [primrecSucc] at hneg
      have hgt : S.w d 1 < S.w d τ :=   by
        rw [Valuation.map_one]
        refine lt_of_not_ge fun hle     => ?_
        rcases (primrecSuccIff_41 inlInProof_57         one_ne_zero).mp hle with h | ⟨_, h'⟩
        · rw [S.size, hτ.2.2.1, primrecSuccIdentity_25.1] at h; exact lt_irrefl _ h
        · rw [primrecSuccIdentity_25.2] at h';         omega
      exact (congrArg primrecSucc (Valuation.map_add_eq_of_lt_left _ hgt)).le
    · rw [not_lt] at hneg; exact hPrimrecSuccIdentity_4.trans hneg
  have hClosedBallMembership : S.w d (τ + 1) ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ1) ha
  have hnn : (S.w d (τ + 1) ^ 2 * S.w d (subringIdentity D (u 1 / u 3))) ^ 7 ≤
      LevelSeven.pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [levelSevenEqSubringIdentity_2 D (S.w d) (toFunInvFun 2 u) (S.w d (u 3)) hValuationDistinct_45 (fun i => hNdImpl d _), ← hsecImpl]
    exact le_of_eq (by simp [toFunInvFun, Equiv.swap_apply_def])
  have hNeInProof : LevelSeven.maxWronskianRatio D (S.w d) u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hInlInrIdentity_11 := levelSevenLeSubringIdentity hu inlInr hNdImpl hτ d hNeInProof
  have hDir_37 := primrecSuccIdentity_29 hS hτ d
  obtain ⟨hm1, hm2Impl⟩ := mulEqPrimrecSucc_6 (pow_ne_zero 2 hτ1) ha
  obtain ⟨hq1Impl, hq2Impl⟩ := powEqPrimrecSucc_9 hτ1 2
  obtain ⟨hp1, hp2⟩ := powEqPrimrecSucc_9 hClosedBallMembership 7
  have hla : logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) = logLeNatAbs (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) := S.size d _
  have hep : LevelSeven.maxWronskianRatio D (S.w d) u ≤ (S.w d (τ + 1) ^ 2 * S.w d (subringIdentity D (u 1 / u 3))) ^ 7 := by
    rw [primrecSuccIff_41 hNeInProof (pow_ne_zero 7 hClosedBallMembership), hp1, hp2, hm1, hm2Impl, hq1Impl, hq2Impl, hAddEqSize]
    push_cast at hInlInrIdentity_11 hDir_37 ⊢
    rcases lt_or_eq_of_le hInlInrIdentity_11 with h | h
    · left; linarith
    · right; constructor
      · linarith
      · rw [hDir_37]; nlinarith [hPrimrecSuccEqBy_5]
  exact absurd (lt_of_lt_of_le hd (hep.trans hnn)) (lt_irrefl _)

theorem symbolEqSubringIdentity_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (listHeightLog : h ≠ 0) :
    symbol D δ (g * g') h - symbol D δ g h - symbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * subringIdentity D h := by
  unfold symbol subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem symbolEqSubringIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {h : F} (listHeightLog : h ≠ 0) :
    symbol D δ (-1) h = -δ (-1) * subringIdentity D h := by
  unfold symbol subringIdentity
  rw [map_neg, Derivation.map_one_eq_zero]
  field_simp
  ring

theorem castOfNatMulZeroLe_2 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := hA.mul 0 0
  have h1 := hA.mul 1 1
  have hs := hA.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, sub_zero, Valuation.map_zero,
    Valuation.map_one, mul_one, one_mul, add_neg_cancel, Valuation.map_neg, max_self] at h0 h1 hs
  have hd0Impl : δ 0 = 0 := by simpa using h0
  rw [hd0Impl, zero_sub] at hs
  have h1Impl : w (δ 1) ≤ w 2 := by
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]; exact h1
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1Impl)
  rw [Valuation.map_neg]; exact hs

theorem mulBoundInProof_397 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a x : F) (ha : w a ≤ w 2) : w (a * x / 2) ≤ w x := by
  have ht : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm (w x)]
  gcongr

theorem mulLeSubringIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (listHeightLog : h ≠ 0) :
    w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) ∧
      w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
  by_cases h2 : (2 : F) = 0
  · simp [jjImpl, h2]
  have e1 : jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * subringIdentity D h / 2 := by
    rw [← symbolEqSubringIdentity_4 D δ hg hg' listHeightLog]; unfold jjImpl; ring
  have e2 : jjImpl D δ (-1) h = -δ (-1) * subringIdentity D h / 2 := by
    unfold jjImpl; rw [symbolEqSubringIdentity_5 D δ listHeightLog]
  rw [e1, e2]
  refine ⟨mulBoundInProof_397 w h2 _ _ ?_, mulBoundInProof_397 w h2 _ _ ?_⟩
  · have hm := hA.mul g g'
    rw [Nat.cast_ofNat] at hm
    have hgg : w (g * g') ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hg hg')
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgg), map_mul w g g']
    exact hm
  · rw [Valuation.map_neg]; exact castOfNatMulZeroLe_2 w δ hA

theorem subLeMax_43 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (listHeightLog : h ≠ 0) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2InProof_4 : ((2 : ℕ) : F) = 2 := by norm_num
  simp only [h2InProof_4] at hφ
  have hsym : symbol D (S.δ d) g h - symbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * subringIdentity D h - (S.δ d h - S.δ0 h - φ * D h) / h * subringIdentity D g := by
    simp only [symbol, subringIdentity]
    field_simp
    ring
  have hkeyImpl : jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h =
      ((S.δ d g - S.δ0 g - φ * D g) / g * subringIdentity D h -
        (S.δ d h - S.δ0 h - φ * D h) / h * subringIdentity D g) / 2 := by
    simp only [jjImpl]
    rw [← sub_div, hsym]
  rw [hkeyImpl]
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, Valuation.map_zero]
    exact zero_le
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hq : ∀ x : F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.finsuppStrictBound 2 := by
    intro x hx
    have hwx : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hwx)]
    exact hφ x
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) (hq h listHeightLog)

theorem xLeY_29 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem subringIdentityIdentity_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {s : F} (hs : s ^ 2 = 1) (x : F) : subringIdentity D (s * x) = subringIdentity D x := by
  have h : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, one_mul]
  · rw [eq_neg_of_add_eq_zero_left h]
    unfold subringIdentity
    rw [neg_one_mul, map_neg, neg_div_neg_eq]

theorem symbolEq_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  simp only [jjImpl, symbol]
  ring

theorem valueEqZero_847 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : jjImpl D δ g g = 0 := by
  simp only [jjImpl, symbol, sub_self, zero_div]

theorem subringIdentityBound_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) {h : F}
    (listHeightLog : h ≠ 0) : w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) := by
  have e := (mulLeSubringIdentity_11 D w δ hA one_ne_zero one_ne_zero listHeightLog).1
  rwa [one_mul, show jjImpl D δ 1 h - jjImpl D δ 1 h - jjImpl D δ 1 h = -jjImpl D δ 1 h by ring,
    Valuation.map_neg] at e

theorem mulLeA_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (listHeightLog : h ≠ 0) {A : Γ} (hom : w (subringIdentity D h) ≤ A)
    (h1 : w (jjImpl D δ g h) ≤ A) (h2 : w (jjImpl D δ g' h) ≤ A) : w (jjImpl D δ (g * g') h) ≤ A := by
  have e := (mulLeSubringIdentity_11 D w δ hA hg hg' listHeightLog).1
  rw [show jjImpl D δ (g * g') h =
      (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) + jjImpl D δ g h + jjImpl D δ g' h by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le (e.trans hom) h1)) h2)

theorem aBound_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F}
    (hg : g ≠ 0) (listHeightLog : h ≠ 0) {A : Γ} (hom : w (subringIdentity D h) ≤ A) (h1 : w (jjImpl D δ g h) ≤ A) :
    w (jjImpl D δ g⁻¹ h) ≤ A := by
  have e := (mulLeSubringIdentity_11 D w δ hA hg (inv_ne_zero hg) listHeightLog).1
  rw [mul_inv_cancel₀ hg] at e
  have e1 := subringIdentityBound_24 D w δ hA listHeightLog
  rw [show jjImpl D δ g⁻¹ h =
      jjImpl D δ 1 h - (jjImpl D δ 1 h - jjImpl D δ g h - jjImpl D δ g⁻¹ h) - jjImpl D δ g h by ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le (e1.trans hom) (e.trans hom))) h1)

theorem subringIdentityBound_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) {s h : F}
    (hs : s ^ 2 = 1) (listHeightLog : h ≠ 0) : w (jjImpl D δ s h) ≤ w (subringIdentity D h) := by
  have h' : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h' with h' | h'
  · rw [sub_eq_zero.mp h']
    exact subringIdentityBound_24 D w δ hA listHeightLog
  · rw [eq_neg_of_add_eq_zero_left h']
    exact (mulLeSubringIdentity_11 D w δ hA one_ne_zero one_ne_zero listHeightLog).2

theorem mulLeA_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) {s a b h : F}
    (hs : s ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (listHeightLog : h ≠ 0) {A : Γ} (hom : w (subringIdentity D h) ≤ A)
    (h1 : w (jjImpl D δ a h) ≤ A) (h2 : w (jjImpl D δ b h) ≤ A) : w (jjImpl D δ (s * (a / b)) h) ≤ A := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [div_eq_mul_inv]
  refine mulLeA_4 D w δ hA hs0 (mul_ne_zero ha (inv_ne_zero hb)) listHeightLog hom
    ((subringIdentityBound_31 D w δ hA hs listHeightLog).trans hom) ?_
  exact mulLeA_4 D w δ hA ha (inv_ne_zero hb) listHeightLog hom h1
    (aBound_16 D w δ hA hb listHeightLog hom h2)

theorem levelSevenEqPow {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (c : Γ) (hc : c ≠ 0)
    (h : ∀ i, w (v i) = c) : LevelSeven.matrixIdentityEqToP D w δ v = w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  unfold LevelSeven.matrixIdentityEqToP
  rw [cIdentity_52 w v c h, map_mul, map_pow, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hc)

theorem mulLeSubringIdentity_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) :
    (∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) ∧
      ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
        S.finsuppStrictBound (jjImpl D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧
          ∀ d, S.finsuppStrictBound (jjImpl D (S.δ d) (s * (u i / u j)) (t * (u k / u l))) ≤
            S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
  have hu : LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨inlInr, -⟩ := existsMemEqSupUnivEq_3 S hS.2.2.2.2.2.2.2
  have hnA : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← inlInr 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hep := levelSevenEqSubringIdentity hu inlInr hτ
  have hom : ∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro i j
    have hle : LevelSeven.pp D S.finsuppStrictBound u i j ≤ LevelSeven.maxWronskianRatio D S.finsuppStrictBound u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D S.finsuppStrictBound u c.1 c.2)
        (Finset.mem_univ (i, j))
    rw [levelSevenEqSubringIdentity_2 D S.finsuppStrictBound u _ hnA inlInr, hep] at hle
    exact xLeY_29 hle
  have hk : ∀ k : Fin 4, S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro k
    have h1 : LevelSeven.matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k) ≤ univSup_12 D S.finsuppStrictBound S.δ0 u :=
      Finset.le_sup (f := fun k : Fin 4 => LevelSeven.matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ k)
    rw [levelSevenEqPow D S.finsuppStrictBound S.δ0 (u ∘ Equiv.swap 0 k) _ hnA (fun i => inlInr _)] at h1
    exact xLeY_29 ((h1.trans hJImpl).trans_eq hep)
  have tendstoGtAtTop : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    simpa using hk 0
  have r1 : S.finsuppStrictBound (jjImpl D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 1
  have r2 : S.finsuppStrictBound (jjImpl D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 2
  have hr : ∀ a, u a / u 3 ≠ 0 := fun a => div_ne_zero (hu.ne a) (hu.ne 3)
  have equivPerm : ∀ g h : F, S.finsuppStrictBound (jjImpl D S.δ0 g h) = S.finsuppStrictBound (jjImpl D S.δ0 h g) := fun g h => by
    rw [symbolEq_7, Valuation.map_neg]
  have base : ∀ a b : Fin 4, S.finsuppStrictBound (jjImpl D S.δ0 (u a / u 3) (u b / u 3)) ≤
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have famCondition_2 : u 3 / u 3 = 1 := div_self (hu.ne 3)
    have zero : ∀ g, S.finsuppStrictBound (jjImpl D S.δ0 g g) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := fun g => by
      rw [valueEqZero_847, Valuation.map_zero]; exact zero_le
    have one : ∀ b, S.finsuppStrictBound (jjImpl D S.δ0 (u 3 / u 3) (u b / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) :=
      fun b => by
        rw [famCondition_2]; exact (subringIdentityBound_24 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity (hr b)).trans (hom b 3)
    have one' : ∀ a, S.finsuppStrictBound (jjImpl D S.δ0 (u a / u 3) (u 3 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) :=
      fun a => (equivPerm _ _).trans_le (one a)
    intro a b
    match a, b with
    | 0, 0 => exact zero _
    | 0, 1 => exact (equivPerm _ _).trans_le r2
    | 0, 2 => exact r1
    | 0, 3 => exact one' _
    | 1, 0 => exact r2
    | 1, 1 => exact zero _
    | 1, 2 => exact tendstoGtAtTop
    | 1, 3 => exact one' _
    | 2, 0 => exact (equivPerm _ _).trans_le r1
    | 2, 1 => exact (equivPerm _ _).trans_le tendstoGtAtTop
    | 2, 2 => exact zero _
    | 2, 3 => exact one' _
    | 3, 0 => exact one _
    | 3, 1 => exact one _
    | 3, 2 => exact one _
    | 3, 3 => exact zero _
  have gen : ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
      S.finsuppStrictBound (jjImpl D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    intro s t hs ht i j k l
    have q : ∀ a b, u a / u b = (u a / u 3) / (u b / u 3) := fun a b =>
      (div_div_div_cancel_right₀ (hu.ne 3) _ _).symm
    have ht0Impl : t ≠ 0 := by rintro rfl; norm_num at ht
    have hh : t * (u k / u l) ≠ 0 := mul_ne_zero ht0Impl (div_ne_zero (hu.ne k) (hu.ne l))
    have hSubringIdentityIdentity_6 : S.finsuppStrictBound (subringIdentity D (t * (u k / u l))) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
      rw [subringIdentityIdentity_100 D ht]; exact hom k l
    have matrixMembership_3 : ∀ a, S.finsuppStrictBound (jjImpl D S.δ0 (u a / u 3) (t * (u k / u l))) ≤
        S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
      intro a
      rw [equivPerm, q k l]
      exact mulLeA_3 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity ht (hr k) (hr l) (hr a) (hom a 3)
        (base k a) (base l a)
    rw [q i j]
    exact mulLeA_3 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity hs (hr i) (hr j) hh hSubringIdentityIdentity_6 (matrixMembership_3 i) (matrixMembership_3 j)
  refine ⟨hom, fun s t hs ht i j k l => ⟨gen s t hs ht i j k l, fun d => ?_⟩⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have ht0Impl : t ≠ 0 := by rintro rfl; norm_num at ht
  have hC := subLeMax_43 S d (mul_ne_zero hs0 (div_ne_zero (hu.ne i) (hu.ne j)))
    (mul_ne_zero ht0Impl (div_ne_zero (hu.ne k) (hu.ne l)))
  rw [subringIdentityIdentity_100 D hs, subringIdentityIdentity_100 D ht] at hC
  rw [show jjImpl D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) =
      (jjImpl D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) -
        jjImpl D S.δ0 (s * (u i / u j)) (t * (u k / u l))) +
        jjImpl D S.δ0 (s * (u i / u j)) (t * (u k / u l)) by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le (hC.trans (max_le (hom i j) (hom k l))) (gen s t hs ht i j k l))

theorem subringIdentityStrictBound_5 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) :
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
  have hu : LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  have inlInr := (existsMemEqSupUnivEq_3 S hS.2.2.2.2.2.2.2).1
  have hep := levelSevenEqSubringIdentity (S := S) hu inlInr hτ
  have ha0 : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h0 : S.finsuppStrictBound (prodMemF D S.δ0 q0 u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
    have hA := powLtMax hS
    rw [max_eq_left hJImpl, hep, ← pow_mul, mul_comm 7 2, pow_mul] at hA
    exact lt_of_pow_lt_pow_left' 7 hA
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hU := hS.1.1.2.2.2 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d _ _ hg hh'
  obtain ⟨hD1, hD2Impl⟩ := mulLeSubringIdentity_10 hS hτ hJImpl
  have hneg : ∀ x : F, -x = (-1) * x := fun x => by ring
  have hom : ∀ x : F, subringIdentity D (-x) = subringIdentity D x := by
    intro x; unfold subringIdentity; rw [map_neg, neg_div_neg_eq]
  have hs : size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    unfold size
    refine max_le ?_ (max_le ?_ ?_)
    · rw [neg_div (u 3) (u 1), neg_div (u 3) (u 2), hneg (u 1 / u 3), hneg (u 2 / u 3)]
      exact (hD2Impl (-1) (-1) (by norm_num) (by norm_num) 1 3 2 3).1
    · rw [neg_div, hom]
    · rw [neg_div, hom]; exact hD1 2 3
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; simpa using this
  have hpos : 0 < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 ha0)
  have hdiff : S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
    refine lt_of_le_of_lt hU ?_
    calc S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2
        ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _
      _ < 1 * S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := mul_lt_mul_of_pos_right h2 hpos
      _ = S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := one_mul _
  calc S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u)
      = S.finsuppStrictBound ((prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u) + prodMemF D S.δ0 q0 u) := by rw [sub_add_cancel]
    _ ≤ max (S.finsuppStrictBound (prodMemF D (S.δ d) (q d) u - prodMemF D S.δ0 q0 u)) (S.finsuppStrictBound (prodMemF D S.δ0 q0 u)) :=
        Valuation.map_add _ _ _
    _ < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := max_lt hdiff h0

theorem powStrictBound_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {a : Γ} (ha : a ≠ 0) {z m : F}
    (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2) (hm : S.finsuppStrictBound m ≤ a) : S.finsuppStrictBound z < a ^ 2 := by
  by_cases hz0Impl : z = 0
  · subst hz0Impl; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (pow_ne_zero 2 ha)
  have hwz : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz0Impl
  have hR : S.w d 2 * S.w d m ^ 2 ≠ 0 := fun h => hwz (le_antisymm (h ▸ hz) zero_le)
  have h2 : S.w d 2 ≠ 0 := left_ne_zero_of_mul hR
  have hm0 : S.w d m ≠ 0 := fun h => hR (by rw [h]; simp)
  have hmm : m ≠ 0 := fun h => hm0 (by rw [h, Valuation.map_zero])
  have memComplSingletonIff : (2 : F) ≠ 0 := fun h => h2 (by rw [h, Valuation.map_zero])
  have hValuationDistinct_62 : S.finsuppStrictBound m ≠ 0 := (Valuation.ne_zero_iff _).mpr hmm
  have hl1Impl : logLeNatAbs (S.w d z) ≤ logLeNatAbs (S.w d 2 * S.w d m ^ 2) := by
    rcases (primrecSuccIff_41 hwz hR).mp hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hmul := mulEqPrimrecSucc_6 h2 (pow_ne_zero 2 hm0)
  have hpowImpl := powEqPrimrecSucc_9 hm0 2
  have hs : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hSmallIdentity_2 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := ltOfLeOfLtZeroLeLt ((Valuation.ne_zero_iff _).mpr memComplSingletonIff) (S.hPrimrecSuccEqZero 2)
      (by rw [← Valuation.map_one S.finsuppStrictBound]; exact S.hPrimrecSuccEqZero 1) hs
    rwa [primrecSuccIdentity_25.1] at this
  have hlm : logLeNatAbs (S.finsuppStrictBound m) ≤ logLeNatAbs a := by
    rcases (primrecSuccIff_41 hValuationDistinct_62 ha).mp hm with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hpa := powEqPrimrecSucc_9 ha 2
  apply xLtY_9 (pow_ne_zero 2 ha)
  rw [hmul.1, hpowImpl.1, S.size d 2, S.size d m, S.size d z] at hl1Impl
  rw [hpa.1]
  push_cast at hl1Impl ⊢
  linarith

theorem maxIdentity_264 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {a M N : Γ} (hM : ∃ m, M = S.w d m ∧ S.finsuppStrictBound m ≤ a)
    (hN : ∃ m, N = S.w d m ∧ S.finsuppStrictBound m ≤ a) : ∃ m, max M N = S.w d m ∧ S.finsuppStrictBound m ≤ a := by
  rcases max_choice M N with e | e <;> rw [e]
  · exact hM
  · exact hN

theorem sizeIdentity_16 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {a : Γ} {g h : F} (hj : S.finsuppStrictBound (jjImpl D (S.δ d) g h) ≤ a)
    (hg : S.finsuppStrictBound (subringIdentity D g) ≤ a) (listHeightLog : S.finsuppStrictBound (subringIdentity D h) ≤ a) :
    ∃ m, size D (S.w d) (S.δ d) g h = S.w d m ∧ S.finsuppStrictBound m ≤ a :=
  maxIdentity_264 S d ⟨_, rfl, hj⟩ (maxIdentity_264 S d ⟨_, rfl, hg⟩ ⟨_, rfl, listHeightLog⟩)

theorem symbolEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  simp only [natDegreeIdentity, jjImpl, symbol]
  ring

theorem subringIdentityIdentity_213 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem addLtSubringIdentity_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) :
    S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (toFunInvFun 2 u) + prodMemF D (S.δ d) (q d) u) <
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
  have hu : LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h2InProof_3 : S.w d 2 < 1 := by
    have h : S.finsuppStrictBound (2 : F) < S.finsuppStrictBound 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using valuationNeZeroIffLt_2 S h d
  have fieldRangeInProof_4 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hS.2.2.2.2.1 d)
  have hValuationEqValuationLeOneIff := mulLeSubringIdentity_10 hS hτ hJImpl
  have ha : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hR : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      z ≠ 0 ∧ S.finsuppStrictBound (subringIdentity D z) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧
        S.finsuppStrictBound (jjImpl D (S.δ d) z z') ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rintro z z' ⟨s, i, j, hs, rfl⟩ ⟨t, k, l, ht, rfl⟩
    have hs2Impl : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ht2Impl : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ((hValuationEqValuationLeOneIff.2 s t hs2Impl ht2Impl i j k l).2 d)⟩
    · refine mul_ne_zero ?_ (div_ne_zero (hu.ne i) (hu.ne j))
      rcases hs with rfl | rfl <;> norm_num
    · rcases hs with rfl | rfl
      · rw [one_mul]; exact hValuationEqValuationLeOneIff.1 i j
      · rw [neg_one_mul, subringIdentityIdentity_213]; exact hValuationEqValuationLeOneIff.1 i j
  have heightLeFinrank : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      ∃ m, size D (S.w d) (S.δ d) z z' = S.w d m ∧ S.finsuppStrictBound m ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) :=
    fun z z' hz hz' => sizeIdentity_16 S d (hR z z' hz hz').2.2 (hR z z' hz hz').2.1
      (hR z' z hz' hz).2.1
  have Rx : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 1 / u 3 = s * (u i / u j) :=
    ⟨-1, 1, 3, Or.inr rfl, by ring⟩
  have SingleSubAddCancelCondition : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 2 / u 3 = s * (u i / u j) :=
    ⟨-1, 2, 3, Or.inr rfl, by ring⟩
  have subringPadicAlgCl : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 3 / u 1 = s * (u i / u j) :=
    ⟨-1, 3, 1, Or.inr rfl, by ring⟩
  have qInProof : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -(-u 3 / u 1) = s * (u i / u j) :=
    ⟨1, 3, 1, Or.inl rfl, by ring⟩
  have ratFuncSubmodule : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ (-1 : F) = s * (u i / u j) :=
    ⟨-1, 1, 1, Or.inr rfl, by rw [div_self h1]; ring⟩
  obtain ⟨x, hx⟩ : ∃ x : F, x = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : F, y = -u 2 / u 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : F, g = -u 3 / u 1 := ⟨_, rfl⟩
  rw [← hx] at Rx
  rw [← hy] at SingleSubAddCancelCondition
  rw [← hg] at subringPadicAlgCl qInProof
  have hx0 := (hR x x Rx Rx).1
  have hy0 := (hR y y SingleSubAddCancelCondition SingleSubAddCancelCondition).1
  have hg0 := (hR g g subringPadicAlgCl subringPadicAlgCl).1
  have hDistNonnegIdentity_2 := (hR _ _ qInProof qInProof).1
  have hm0 := (hR _ _ ratFuncSubmodule ratFuncSubmodule).1
  have hxg : x * g = (-1) * (-1) := by rw [hx, hg]; field_simp
  set Q := q d with hQ
  set δ := S.δ d with hδ
  have cardGt : prodMemF D δ Q (toFunInvFun 2 u) = natDegreeIdentity D δ Q (y * -g) g := by
    rw [symbolEq_5]
    show natDegreeIdentity D δ Q (-u 3 / u 1) (-u 2 / u 1) = _
    congr 1
    · exact hg.symm
    · rw [hy, hg]; field_simp
  have synthInstanceCheckSynthOrder : prodMemF D δ Q u = natDegreeIdentity D δ Q x y := by rw [hx, hy]; rfl
  have s1 : natDegreeIdentity D δ Q ((-1) * g) g = natDegreeIdentity D δ Q (-g) g := by rw [neg_one_mul]
  have s2 : natDegreeIdentity D δ Q (x * g) y = natDegreeIdentity D δ Q ((-1) * (-1)) y := by rw [hxg]
  have s4Impl : natDegreeIdentity D δ Q y g = natDegreeIdentity D δ Q g y := symbolEq_5 D δ Q y g
  have key : prodMemF D δ Q (toFunInvFun 2 u) + prodMemF D δ Q u =
      (natDegreeIdentity D δ Q (y * -g) g - natDegreeIdentity D δ Q y g - natDegreeIdentity D δ Q (-g) g) +
      (natDegreeIdentity D δ Q ((-1) * g) g - natDegreeIdentity D δ Q (-1) g - natDegreeIdentity D δ Q g g) +
      (natDegreeIdentity D δ Q (-1) g - subringIdentity D g ^ 2) + (natDegreeIdentity D δ Q g g - subringIdentity D g ^ 2) +
      -(natDegreeIdentity D δ Q (x * g) y - natDegreeIdentity D δ Q x y - natDegreeIdentity D δ Q g y) +
      (natDegreeIdentity D δ Q ((-1) * (-1)) y - natDegreeIdentity D δ Q (-1) y - natDegreeIdentity D δ Q (-1) y) +
      (natDegreeIdentity D δ Q (-1) y - subringIdentity D y ^ 2) + (natDegreeIdentity D δ Q (-1) y - subringIdentity D y ^ 2) +
      2 * subringIdentity D g ^ 2 + 2 * subringIdentity D y ^ 2 := by
    linear_combination cardGt + synthInstanceCheckSynthOrder + s4Impl - s1 + s2
  rw [key]
  have tr := fun {z m : F} (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2)
    (hm : S.finsuppStrictBound m ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) => powStrictBound_103 S d ha hz hm
  have hPowBound_145 : ∀ {z : F} {M : Γ}, S.w d z ≤ S.w d 2 * M ^ 2 →
      (∃ m, M = S.w d m ∧ S.finsuppStrictBound m ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) →
      S.finsuppStrictBound z < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
    rintro z M hz ⟨m, rfl, hm⟩
    exact tr hz hm
  have sq2Impl : ∀ z : F, S.finsuppStrictBound (subringIdentity D z) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) →
      S.finsuppStrictBound (2 * subringIdentity D z ^ 2) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
    intro z hz
    exact tr (by rw [map_mul, map_pow]) hz
  have existsIsIntegralStar := (hR g g subringPadicAlgCl subringPadicAlgCl).2.1
  have hDir_24 := (hR y y SingleSubAddCancelCondition SingleSubAddCancelCondition).2.1
  have E1Impl := hPowBound_145 (fieldRangeInProof_4 y g (-g) hy0 hg0 hDistNonnegIdentity_2).1
    (maxIdentity_264 S d (heightLeFinrank y g SingleSubAddCancelCondition subringPadicAlgCl) (heightLeFinrank _ g qInProof subringPadicAlgCl))
  have E2 := hPowBound_145 (fieldRangeInProof_4 (-1) g g hm0 hg0 hg0).1
    (maxIdentity_264 S d (heightLeFinrank _ g ratFuncSubmodule subringPadicAlgCl) (heightLeFinrank g g subringPadicAlgCl subringPadicAlgCl))
  have E3 := tr (fieldRangeInProof_4 g g g hg0 hg0 hg0).2.1 existsIsIntegralStar
  have SubPairwiseCondition := tr (fieldRangeInProof_4 g g g hg0 hg0 hg0).2.2.1 existsIsIntegralStar
  have FullCondition := hPowBound_145 (fieldRangeInProof_4 x y g hx0 hy0 hg0).1
    (maxIdentity_264 S d (heightLeFinrank x y Rx SingleSubAddCancelCondition) (heightLeFinrank g y subringPadicAlgCl SingleSubAddCancelCondition))
  rw [← Valuation.map_neg] at FullCondition
  have E6 := hPowBound_145 (fieldRangeInProof_4 (-1) y (-1) hm0 hy0 hm0).1
    (maxIdentity_264 S d (heightLeFinrank _ y ratFuncSubmodule SingleSubAddCancelCondition) (heightLeFinrank _ y ratFuncSubmodule SingleSubAddCancelCondition))
  have E7 := tr (fieldRangeInProof_4 y y y hy0 hy0 hy0).2.1 hDir_24
  have E8 := sq2Impl g existsIsIntegralStar
  have NumberFieldIndepConditionCondition_4 := sq2Impl y hDir_24
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ E1Impl E2) E3) SubPairwiseCondition) FullCondition) E6)
    E7) E7) E8) NumberFieldIndepConditionCondition_4

theorem powEqSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) {g h : F} (hg : g ≠ 0) (listHeightLog : h ≠ 0) :
    h ^ 2 * natDegreeIdentity D δ q g h =
      (h * jjImpl D δ g h) ^ 2 + q g / g ^ 2 * D h ^ 2 + q h * subringIdentity D g ^ 2 + h * subringIdentity D g * D h := by
  unfold natDegreeIdentity
  simp only [subringIdentity]
  field_simp

theorem mulStrictBound_30 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y z : F} (hz : S.finsuppStrictBound z = 1) (hy : y ≠ 0)
    (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : S.w d x < S.w d y * S.w d z := by
  have hz0Impl : z ≠ 0 := by rintro rfl; simp at hz
  have distInProof_13 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have distMvPolynomial : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz0Impl
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (mul_ne_zero distInProof_13 distMvPolynomial)
  apply xLtY_9 (mul_ne_zero distInProof_13 distMvPolynomial)
  rw [(mulEqPrimrecSucc_6 distInProof_13 distMvPolynomial).1, S.size d x, S.size d y, S.size d z, hz, primrecSuccIdentity_25.1,
    add_zero]
  exact ltOfLeOfLtZeroLeLt ((Valuation.ne_zero_iff _).mpr hx) (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) h

theorem mulLtPow_8 {F : Type} [Field F] (w : Valuation F Γ) {m a : F} (h2 : w 2 < 1)
    (ha : a ≠ 0) (hm : w m ≤ w a) : w (2 * m * a) < w (a ^ 2) := by
  have hwa : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_mul, map_mul, map_pow, sq, mul_assoc]
  calc w 2 * (w m * w a) ≤ w 2 * (w a * w a) := by gcongr
    _ < 1 * (w a * w a) := mul_lt_mul_of_pos_right h2 (mul_pos hwa hwa)
    _ = w a * w a := one_mul _

theorem subringIdentityStrictBound_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) < maxWronskianRatio D (S.w d) u) :
    S.w d (((u 0 + u 3) / u 1 * jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2 -
        subringIdentity D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) <
      (S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
  have hu : LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨inlInr, hNdImpl⟩ := existsMemEqSupUnivEq_3 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hAddNeZero_2 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  obtain ⟨hτ1, hDir_43⟩ := subringIdentityIdentity_202 hS hτ d hd
  have finiteDimensionalInProof_43 := hS.2.2.2.2.1 d
  have fieldRangeInProof_4 := hS.1.1.2.1
  obtain ⟨-, hValuationEqValuationLeOneIff⟩ := mulLeSubringIdentity_10 hS hτ hJImpl
  have hE0 := subringIdentityStrictBound_5 hS hτ hJImpl d
  have hF0 := addLtSubringIdentity_3 hS hτ hJImpl d
  have ha0 : subringIdentity D (u 1 / u 3) ≠ 0 := hτ.1
  have inlInProof_57 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hValuationIdentity_24 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hPowEqLeMulOfOneLeLeft_4 : S.w d (2 : F) < 1 := by
    have := valuationNeZeroIffLt_2 S (x := (2 : F)) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb0Impl : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero hAddNeZero_2 h1
  have hnA : 0 < maxCoordinateValuation S.finsuppStrictBound u := by
    rw [← inlInr 1]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h1)
  have hAddEqBy_170 : S.finsuppStrictBound ((u 0 + u 3) / u 1) < 1 := by
    rw [map_div₀, inlInr 1, div_lt_one₀ hnA]
    exact hS.2.2.2.2.2.2.2 0 3
  have hAddEqBy_159 : S.w d ((u 0 + u 3) / u 1) < 1 := by
    have := valuationNeZeroIffLt_2 S (x := (u 0 + u 3) / u 1) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb1 : 1 + (u 0 + u 3) / u 1 = -u 2 / u 1 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    field_simp
    linear_combination this
  have hAddEqValuation_6 : S.w d (1 + (u 0 + u 3) / u 1) = 1 := by
    rw [hb1, map_div₀, Valuation.map_neg, hNdImpl d 2, hNdImpl d 1,
      div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hg0 : -u 3 / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3) h1
  have hMem_25 : S.w d (-u 3 / u 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, hNdImpl d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have subringIdentity_58 : subringIdentity D (-u 3 / u 1) = -subringIdentity D (u 1 / u 3) := by
    rw [subringIdentityIdentity_172 D (neg_ne_zero.mpr h3) h1, subringIdentityIdentity_172 D h1 h3]
    unfold subringIdentity
    rw [map_neg, neg_div_neg_eq]
    ring
  have hDb : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * subringIdentity D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold subringIdentity
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have hMapDivIdentity_4 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, hNdImpl d 2, hNdImpl d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hAddEqSubringIdentity : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [hDb, Valuation.map_neg, map_mul, hMapDivIdentity_4, one_mul, hDir_43]
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hσ2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  have hEqInProof_48 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have permInProof_12 : prodMemF D (S.δ d) (q d) (toFunInvFun 2 u) =
      natDegreeIdentity D (S.δ d) (q d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1) := by
    rw [hb1, show toFunInvFun 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [prodMemF, Function.comp_apply, hσ1, hσ2, hEqInProof_48]
  have hSubringIdentityEqBy_3 : S.finsuppStrictBound (prodMemF D (S.δ d) (q d) (toFunInvFun 2 u)) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3) ^ 2) := by
    rw [map_pow]
    have e : prodMemF D (S.δ d) (q d) (toFunInvFun 2 u) =
        (prodMemF D (S.δ d) (q d) (toFunInvFun 2 u) + prodMemF D (S.δ d) (q d) u) - prodMemF D (S.δ d) (q d) u := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF0 hE0)
  have hjj : S.finsuppStrictBound (jjImpl D (S.δ d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1)) ≤
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    have := (hValuationEqValuationLeOneIff (-1) (-1) (by norm_num) (by norm_num) 3 1 2 1).2 d
    rwa [neg_one_mul, neg_one_mul, ← neg_div, ← neg_div, ← hb1] at this
  have frameInProof_5 := (fieldRangeInProof_4 K F D u hu (S.w d) (S.δ d) (q d) hPowEqLeMulOfOneLeLeft_4 (S.ap d) finiteDimensionalInProof_43 (-u 3 / u 1)
    ((u 0 + u 3) / u 1) 1 hg0 hb0Impl one_ne_zero).2.2.2 hAddEqBy_159.le hAddEqValuation_6
  have hJumpIdentity := powEqSubringIdentity D (S.δ d) (q d) hg0 hb0Impl
  have hobImpl : (u 0 + u 3) / u 1 * subringIdentity D ((u 0 + u 3) / u 1) = D ((u 0 + u 3) / u 1) := by
    unfold subringIdentity; field_simp
  rw [subringIdentity_58] at frameInProof_5 hJumpIdentity
  set b := (u 0 + u 3) / u 1 with hBEqMatrix
  set g := -u 3 / u 1 with hgdef
  set a := subringIdentity D (u 1 / u 3) with hAEqAdd_2
  set E := (1 + b) ^ 2 * natDegreeIdentity D (S.δ d) (q d) g (1 + b) - b ^ 2 * natDegreeIdentity D (S.δ d) (q d) g b -
    b * -a * (subringIdentity D b - -a) with hBallIdentity_2
  have key : (b * jjImpl D (S.δ d) g b) ^ 2 - a * D b =
      (1 + b) ^ 2 * natDegreeIdentity D (S.δ d) (q d) g (1 + b) - E + b * a ^ 2 -
        q d g / g ^ 2 * D b ^ 2 - q d b * a ^ 2 + b * a * D b := by
    rw [hBallIdentity_2]
    linear_combination (-1 : F) * hJumpIdentity + a * hobImpl
  rw [key]
  have hT : ∀ x, S.finsuppStrictBound x < S.finsuppStrictBound (a ^ 2) →
      S.w d x < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    intro x hx
    have := mulStrictBound_30 S d (z := (τ + 1) ^ 2)
      (by rw [map_pow, hτ.2.2.2, one_pow]) (pow_ne_zero 2 ha0) hx
    rwa [map_pow, map_pow, ← mul_pow] at this
  have hwa : 0 < S.w d a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have hwt : 0 < S.w d (τ + 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr inlInProof_57)
  have hZeroLtIffIdentity_9 : 0 < S.finsuppStrictBound a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have t1 : S.w d ((1 + b) ^ 2 * natDegreeIdentity D (S.δ d) (q d) g (1 + b)) <
      (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_pow, hAddEqValuation_6, one_pow, one_mul, ← permInProof_12]
    exact hT _ hSubringIdentityEqBy_3
  have t2 : S.w d E < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [Valuation.map_neg] at frameInProof_5
    refine lt_of_le_of_lt frameInProof_5 ?_
    rcases max_choice (S.w d (jjImpl D (S.δ d) g (1 + b))) (S.w d a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (mulLtPow_8 S.finsuppStrictBound hValuationIdentity_24 ha0 hjj)
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (mulLtPow_8 S.finsuppStrictBound hValuationIdentity_24 ha0 le_rfl)
  have t3Impl : S.w d (b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine hT _ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos hZeroLtIffIdentity_9 2) hAddEqBy_170
  have univPiFinset : S.w d (q d g / g ^ 2 * D b ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_div₀, map_pow, map_pow, hMem_25, one_pow, div_one, hAddEqSubringIdentity]
    have hq : S.w d (q d g) ≤ 1 := by
      have := finiteDimensionalInProof_43.bound g; rwa [hMem_25, one_pow] at this
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hq) ?_
    rw [mul_pow, mul_pow, mul_comm (S.w d a ^ 2)]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hwa 2)
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hwt hτ1 (by norm_num)
  have ltOfLeOfNeSubAddCancel : S.w d (q d b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine lt_of_le_of_lt ?_ (hT (b ^ 2 * a ^ 2) ?_)
    · rw [map_mul, map_mul]
      exact mul_le_mul' (by rw [map_pow]; exact finiteDimensionalInProof_43.bound b) le_rfl
    · rw [map_mul]
      refine mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos hZeroLtIffIdentity_9 2) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le hAddEqBy_170 two_ne_zero
  have powBoundInProof_10 : S.w d (b * a * D b) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_mul, hAddEqSubringIdentity]
    have e : S.w d b * S.w d a * (S.w d (τ + 1) ^ 2 * S.w d a) =
        S.w d b * (S.w d a * S.w d (τ + 1)) ^ 2 := by
      rw [mul_pow, sq, sq]; ac_rfl
    rw [e]
    exact mul_lt_of_lt_one_left (pow_pos (mul_pos hwa hwt) 2) hAddEqBy_159
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_sub_lt _ t1 t2) t3Impl) univPiFinset) ltOfLeOfNeSubAddCancel) powBoundInProof_10

end valuationIdentityLePrimrecSucc_3


theorem subringIdentityLeMul_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) < maxWronskianRatio D (S.w d) u) :
    S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1) ≤ S.w d (u 1 * nonnegativeMaxNonnegative D (S.δ d) (toFunInvFun 2 u)) := by
  obtain ⟨hτ1, hDir_43⟩ := valuationIdentityLePrimrecSucc_3.subringIdentityIdentity_202 hS hτ d hd
  have hmainImpl := valuationIdentityLePrimrecSucc_3.subringIdentityStrictBound_10 hS hτ hJImpl d hd
  have hu : LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨-, hNdImpl⟩ := existsMemEqSupUnivEq_3 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hb0Impl : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero (hu.off 0 3 (by decide)) h1
  have hV : u 3 / u 1 ≠ 0 := div_ne_zero h3 h1
  have hAddNeZero_2 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  have algebraMapInProof_146 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hEqInProof_48 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hG : u 1 * nonnegativeMaxNonnegative D (S.δ d) (toFunInvFun 2 u) =
      (u 0 + u 3) / u 1 * jjImpl D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) * (u 1 / u 3) := by
    rw [show toFunInvFun 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [nonnegativeMaxNonnegative, Function.comp_apply, algebraMapInProof_146, hσ1, hEqInProof_48]
    field_simp
  have hMapDivIdentity_7 : S.w d (u 1 / u 3) = 1 := by
    rw [map_div₀, hNdImpl d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hMapDivIdentity_4 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, hNdImpl d 2, hNdImpl d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hDb : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * subringIdentity D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold subringIdentity
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have hAddEqSubringIdentity : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [hDb, Valuation.map_neg, map_mul, hMapDivIdentity_4, one_mul, hDir_43]
  have ha0 : subringIdentity D (u 1 / u 3) ≠ 0 := hτ.1
  have inlInProof_57 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hwa : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hwt : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr inlInProof_57
  have hT : S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1) ≠ 0 := mul_ne_zero hwa hwt
  have hSubringIdentityEqBy_14 : S.w d (D ((u 0 + u 3) / u 1)) < S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [hAddEqSubringIdentity, sq, mul_assoc, mul_comm (S.w d (subringIdentity D (u 1 / u 3))) (S.w d (τ + 1))]
    calc S.w d (τ + 1) * (S.w d (τ + 1) * S.w d (subringIdentity D (u 1 / u 3)))
        < 1 * (S.w d (τ + 1) * S.w d (subringIdentity D (u 1 / u 3))) :=
          mul_lt_mul_of_pos_right hτ1 (zero_lt_iff.mpr (mul_ne_zero hwt hwa))
      _ = S.w d (τ + 1) * S.w d (subringIdentity D (u 1 / u 3)) := one_mul _
  obtain ⟨hB1, hB2⟩ := valuationIdentityLePrimrecSucc_3.mulLeSubringIdentity_11 D (S.w d) (S.δ d) (S.ap d) (g := -1)
    (g' := u 3 / u 1) (h := (u 0 + u 3) / u 1) (neg_ne_zero.mpr one_ne_zero) hV hb0Impl
  rw [neg_one_mul, ← neg_div] at hB1
  have hJJ : S.w d (jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
      jjImpl D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) ≤ S.w d (subringIdentity D ((u 0 + u 3) / u 1)) := by
    have e : jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
        jjImpl D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) =
        (jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) - jjImpl D (S.δ d) (-1) ((u 0 + u 3) / u 1) -
          jjImpl D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) + jjImpl D (S.δ d) (-1) ((u 0 + u 3) / u 1) := by
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hB1 hB2)
  have hdiff : S.w d ((u 0 + u 3) / u 1 * jjImpl D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) -
      (u 0 + u 3) / u 1 * jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) <
      S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [← mul_sub, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt ?_ hSubringIdentityEqBy_14
    calc S.w d ((u 0 + u 3) / u 1) * S.w d (jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
          jjImpl D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1))
        ≤ S.w d ((u 0 + u 3) / u 1) * S.w d (subringIdentity D ((u 0 + u 3) / u 1)) :=
          by gcongr
      _ = S.w d (D ((u 0 + u 3) / u 1)) := by
          unfold subringIdentity
          rw [← map_mul]
          congr 1
          field_simp [hAddNeZero_2]
  have hsq : S.w d (((u 0 + u 3) / u 1 * jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2) =
      (S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
    have hSubringIdentityIdentity_11 : S.w d (subringIdentity D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) =
        (S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
      rw [map_mul, hAddEqSubringIdentity, mul_pow, sq, sq]; ac_rfl
    rw [← hSubringIdentityIdentity_11] at hmainImpl ⊢
    exact Valuation.map_eq_of_sub_lt _ hmainImpl
  have oneLeExpExp : S.w d ((u 0 + u 3) / u 1 * jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) =
      S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [map_pow] at hsq
    have key : ∀ x y : Γ, x < y → x ^ 2 < y ^ 2 := fun x y h => by
      have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
      rw [sq, sq]
      calc x * x ≤ x * y := by gcongr
        _ < y * y := mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hy)
    rcases lt_trichotomy (S.w d ((u 0 + u 3) / u 1 * jjImpl D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)))
      (S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1)) with h | h | h
    · exact absurd hsq (key _ _ h).ne
    · exact h
    · exact absurd hsq (key _ _ h).ne'
  rw [hG, map_mul, hMapDivIdentity_7, mul_one, Valuation.map_eq_of_sub_lt _ (hdiff.trans_eq oneLeExpExp.symm), oneLeExpExp]

theorem valuationIdentityLePrimrecSucc_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ)
    (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun 2 u) < maxWronskianRatio D (S.w d) u) :
    valuationIdentity_5 u S d ≤ 14 * primrecSucc (maxWronskianRatio D (S.w d) u) + 56 * lamIdentityBlockSize S τ d := by
  have hL := hS.1
  have hu : LevelSeven.SubMatrixRelEqCases D u := hS.2.1
  have hB := hS.2.2.1
  have hF0 := hS.2.2.2.1
  have hF := hS.2.2.2.2.1
  have hZImpl := hS.2.2.2.2.2.2.1
  have hO := hS.2.2.2.2.2.2.2
  have hF' := primrecSuccIdentity_29 hS hτ d
  have polynomialPadicAlgCl_2 := subringIdentityLeMul_2 hS hτ hJImpl d hd
  obtain ⟨ha0, hCardLeG, inlInProof_57, hτ1⟩ := hτ
  obtain ⟨inlInr, hNdImpl⟩ := existsMemEqSupUnivEq_3 S hO
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h2InProof_3 : S.w d 2 < 1 := by
    have h : S.finsuppStrictBound (2 : F) < S.finsuppStrictBound 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using valuationNeZeroIffLt_2 S h d
  have hsym := hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hF d)
  have hu' := levelSeven_6 hu (Equiv.swap 1 3)
  have hIsSymmEqMatrix := hL.2.1 K F D _ hu' (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hF d)
  have hPowEqPowLePowLeft_3 : ∀ i, S.w d ((u ∘ Equiv.swap 1 3) i) = S.w d (u 3) := fun i => hNdImpl d _
  have hEquivIdentity_13 : maxCoordinateValuation (S.w d) (u ∘ Equiv.swap 1 3) = maxCoordinateValuation (S.w d) u := by
    rw [cIdentity_52 _ _ _ hPowEqPowLePowLeft_3, cIdentity_52 _ _ _ (hNdImpl d)]
  have hep := levelSevenIdentity D (S.w d) u (Equiv.swap 1 3) hEquivIdentity_13
  have dirInProof_13 : toFunInvFun 2 u = u ∘ Equiv.swap 1 3 := rfl
  rw [dirInProof_13] at hd polynomialPadicAlgCl_2
  have hCardLeR : dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) := by
    rw [← hsym.2.1 (Equiv.swap 1 3)]; exact hIsSymmEqMatrix.2.2 (by rw [hep]; exact hd)
  have algebraMapInProof_146 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hEqInProof_48 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have valuationAlgebraMap_5 : CondSuccCondition D (S.w d) (u ∘ Equiv.swap 1 3) := by
    refine ⟨by rw [hep]; exact hd, ?_, ?_⟩
    · simp only [Function.comp_apply, algebraMapInProof_146, hσ1]
      exact valuationNeZeroIffLt_2 S (by rw [inlInr 3]; exact hO 0 3) d
    · simp only [Function.comp_apply, algebraMapInProof_146, hσ1, hEqInProof_48]
      exact valuationNeZeroIffLt_2 S (by rw [inlInr 1]; exact hO 0 3) d
  have hjs : maxNonnegative D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) =
      S.w d (u 1 * nonnegativeMaxNonnegative D (S.δ d) (u ∘ Equiv.swap 1 3)) ^ 7 := by
    unfold LevelSeven.maxNonnegative
    rw [if_pos valuationAlgebraMap_5, cIdentity_52 _ _ _ hPowEqPowLePowLeft_3, map_mul, map_pow, map_prod]
    simp only [hPowEqPowLePowLeft_3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_mul, hNdImpl d 1, mul_pow, mul_right_comm, ← pow_add]
  have hscImpl : smallerPairValuationRatio (S.w d) (u ∘ Equiv.swap 1 3) = 1 := by
    unfold smallerPairValuationRatio
    rw [cIdentity_52 _ _ _ hPowEqPowLePowLeft_3]
    simp only [hPowEqPowLePowLeft_3, max_self, min_self]
    exact div_self hN
  have hMaxIdentity_8 : ∀ E, E ≤ maxWronskianRatio D (S.w d) u →
      E ^ 6 * (S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≤ dEqAdd D (S.w d) (S.δ d) u := by
    intro E hE
    rw [hCardLeR]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [hscImpl, one_mul, hep, hjs, ← pow_mul]
    exact mul_le_mul' (pow_le_pow_left' hE 6) (pow_le_pow_left' polynomialPadicAlgCl_2 56)
  have hValueNeZero_27 := levelSevenEqSubringIdentity hu inlInr ⟨ha0, hCardLeG, inlInProof_57, hτ1⟩
  have dirInProof_9 : dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u ^ 14 := by
    unfold LevelSeven.dEqAdd; rw [dif_neg hZImpl]; exact congrArg (· ^ 14) (max_eq_left hJImpl)
  have hcont := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have hZeroLtIffIdentity_9 : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hSubringIdentityIdentity_21 : logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = 98 * logLeNatAbs (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) := by
    rw [hcont, dirInProof_9, hValueNeZero_27, ← pow_mul, (powEqPrimrecSucc_9 hZeroLtIffIdentity_9 _).1]
    norm_num
  have hDir_15 : dEqAdd D (S.w d) (S.δ d) u ≠ 0 := hsym.1
  have hZModNeNegNeZero : τ + 1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hτ1; exact zero_ne_one hτ1
  have hAlgebraMapDistinct_5 : τ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at inlInProof_57; exact zero_ne_one inlInProof_57
  have hwa : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hw1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hZModNeNegNeZero
  have hwt : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr hAlgebraMapDistinct_5
  have hSubringIdentityIdentity_36 : logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) = logLeNatAbs (S.finsuppStrictBound (subringIdentity D (u 1 / u 3))) := S.size d _
  have hAddEqSize : logLeNatAbs (S.w d (τ + 1)) = 0 := by rw [S.size, hτ1]; exact primrecSuccIdentity_25.1
  have hSizeIdentity_30 : logLeNatAbs (S.w d τ) = 0 := by rw [S.size, inlInProof_57]; exact primrecSuccIdentity_25.1
  show primrecSucc (dEqAdd D (S.w d) (S.δ d) u) ≤ _
  unfold lamIdentityBlockSize
  by_cases ht : 0 ≤ primrecSucc (S.w d τ)
  · have hE : S.w d (subringIdentity D (u 1 / u 3)) ^ 7 ≤ maxWronskianRatio D (S.w d) u := by
      rw [← levelSevenEqSubringIdentity_2 D (S.w d) u _ hN (hNdImpl d) 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hC := hMaxIdentity_8 _ hE
    have hCne : (S.w d (subringIdentity D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwa)) (pow_ne_zero _ (mul_ne_zero hwa hw1))
    have hm := mulEqPrimrecSucc_6 (pow_ne_zero 6 (pow_ne_zero 7 hwa))
      (pow_ne_zero 56 (mul_ne_zero hwa hw1))
    have p1 := powEqPrimrecSucc_9 (pow_ne_zero 7 hwa) 6
    have p2 := powEqPrimrecSucc_9 hwa 7
    have p3Impl := powEqPrimrecSucc_9 (mul_ne_zero hwa hw1) 56
    have prodEqMul := mulEqPrimrecSucc_6 hwa hw1
    have hSubringIdentity_34 : logLeNatAbs ((S.w d (subringIdentity D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (subringIdentity D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56) = logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) := by
      rw [hSubringIdentityIdentity_21, hm.1, p1.1, p2.1, p3Impl.1, prodEqMul.1, hAddEqSize, hSubringIdentityIdentity_36]; push_cast; ring
    have subgroupZMod_3 := primrecSuccBound_4 hCne hDir_15 hSubringIdentity_34 hC
    rw [hm.2, p1.2, p2.2, p3Impl.2, prodEqMul.2] at subgroupZMod_3
    push_cast at subgroupZMod_3
    omega
  · rw [not_le] at ht
    have hgt : 1 < S.w d τ := by
      have h1 : (1 : Γ) ≤ S.w d τ := (primrecSuccIff_41 one_ne_zero hwt).mpr
        (Or.inr ⟨by rw [hSizeIdentity_30, primrecSuccIdentity_25.1], by rw [primrecSuccIdentity_25.2]; exact ht.le⟩)
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [← h, primrecSuccIdentity_25.2] at ht
      exact lt_irrefl _ ht
    have hAddIdentity_163 : S.w d (τ + 1) = S.w d τ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hgt)
    have hc : S.w d (subringIdentity D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) := by
      rw [subAddCancelValuationEq S (y := τ ^ 2 * subringIdentity D (u 1 / u 3)) ?_ d, map_mul, map_pow]
      rw [map_mul, map_pow, inlInProof_57, one_pow, one_mul]
      exact hCardLeG
    have hE : (S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))) ^ 7 ≤ maxWronskianRatio D (S.w d) u := by
      rw [← hc, ← levelSevenEqSubringIdentity_2 D (S.w d) u _ hN (hNdImpl d) 2 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (2, 3))
    have hC := hMaxIdentity_8 _ hE
    rw [hAddIdentity_163] at hC
    have hx : S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hwt) hwa
    have hCne : ((S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ (mul_ne_zero hwa hwt))
    have hm := mulEqPrimrecSucc_6 (pow_ne_zero 6 (pow_ne_zero 7 hx))
      (pow_ne_zero 56 (mul_ne_zero hwa hwt))
    have p1 := powEqPrimrecSucc_9 (pow_ne_zero 7 hx) 6
    have p2 := powEqPrimrecSucc_9 hx 7
    have p3Impl := powEqPrimrecSucc_9 (mul_ne_zero hwa hwt) 56
    have prodEqMul := mulEqPrimrecSucc_6 hwa hwt
    have maxLeMaxRightMap := mulEqPrimrecSucc_6 (pow_ne_zero 2 hwt) hwa
    have primrecGtPair := powEqPrimrecSucc_9 hwt 2
    have hSubringIdentity_34 : logLeNatAbs (((S.w d τ ^ 2 * S.w d (subringIdentity D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (subringIdentity D (u 1 / u 3)) * S.w d τ) ^ 56) = logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) := by
      rw [hSubringIdentityIdentity_21, hm.1, p1.1, p2.1, p3Impl.1, prodEqMul.1, maxLeMaxRightMap.1, primrecGtPair.1, hSizeIdentity_30, hSubringIdentityIdentity_36]; push_cast; ring
    have subgroupZMod_3 := primrecSuccBound_4 hCne hDir_15 hSubringIdentity_34 hC
    rw [hm.2, p1.2, p2.2, p3Impl.2, prodEqMul.2, maxLeMaxRightMap.2, primrecGtPair.2] at subgroupZMod_3
    push_cast at subgroupZMod_3
    omega

theorem aLtB_9 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aLeB_26 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : logLeNatAbs a = logLeNatAbs b)
    (h2 : primrecSucc b ≤ primrecSucc a) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero,
    WithZero.unzero_coe] at h1 h2
  rw [WithZero.coe_le_coe]
  rcases (neg_le_neg_iff.mp h2).lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, h⟩)).le
  · have : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      apply ofLex.injective
      exact Prod.ext h1 h
    exact (Multiplicative.toAdd.injective this).le

theorem primrecSuccIdentity_208 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  constructor <;> rfl

theorem neZeroIffZeroLtIffLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hdy : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
  by_cases hx : x = 0
  · subst hx
    simpa [zero_lt_iff] using hdy
  have h0x : S.finsuppStrictBound x ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hx
  have hPrimrecSuccEqZero_9 : S.finsuppStrictBound y ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hy
  apply aLtB_9 ((S.w d).ne_zero_iff.mpr hx) hdy
  rw [S.size, S.size]
  by_contra hle'
  have hle := not_lt.mp hle'
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd h (not_lt.mpr (aLtB_9 hPrimrecSuccEqZero_9 h0x hlt).le)
  · exact absurd h (not_lt.mpr (aLeB_26 hPrimrecSuccEqZero_9 h0x heq (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])))

theorem mapEqOfSubLtSubNegEqAddEq {F : Type} [Field F] (v : Valuation F Γ) {a b : F}
    (h : v (a + b) < v b) : v a = v b := by
  have := v.map_eq_of_sub_lt (y := a) (x := -b) (by rwa [sub_neg_eq_add, v.map_neg])
  rwa [v.map_neg] at this

theorem subringIdentityIdentity_39 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem arithmeticEqSubringIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) {U : Γ} (hU : U ≠ 0) (hvImpl : ∀ k, w (v k) = U)
    (a b : Fin 4) : Arithmetic.LevelSeven.pp D w v a b = w (subringIdentity D (v a / v b)) ^ 7 := by
  have hN : maxCoordinateValuation w v = U := by
    unfold maxCoordinateValuation
    simp only [hvImpl]
    exact Finset.sup_const Finset.univ_nonempty U
  unfold Arithmetic.LevelSeven.pp
  rw [hN, map_mul, map_mul, map_pow, hvImpl, hvImpl, sq, mul_div_cancel_left₀ _ (mul_ne_zero hU hU)]

theorem valuePos_238 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : UltrafilterTendstoTendstoCharZero u S q0 q) {τ : F} (hτ : SubringIdentityCondition u S τ) (d : S.Dir) (i : Fin 3)
    (hd : pairedWronskianRatio D (S.w d) (toFunInvFun i u) < maxWronskianRatio D (S.w d) u) :
    0 < lamIdentityBlockSize S τ d := by
  by_contra hk'
  have hk := not_lt.mp hk'
  simp only [lamIdentityBlockSize, max_le_iff] at hk
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨hA0Impl, hR, inlInProof_57, hτ1⟩ := hτ
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  set finsuppStrictBound := S.finsuppStrictBound with hw0
  set w := S.w d with hw
  set A := subringIdentity D (u 1 / u 3) with hAEqAdd
  set B := subringIdentity D (u 2 / u 3) with hBdefImpl
  set C := subringIdentity D (u 0 / u 3) with hCdef
  have hN : ∀ i, finsuppStrictBound (u i + u 3) < finsuppStrictBound (u 3) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => finsuppStrictBound (u i)
    have h3 : finsuppStrictBound (u 3) = finsuppStrictBound (u k) := mapEqOfSubLtSubNegEqAddEq finsuppStrictBound (by
      have := hO 3 k
      rwa [maxCoordinateValuation, hk] at this)
    intro i
    have := hO i 3
    rwa [maxCoordinateValuation, hk, ← h3] at this
  have hUdImpl : ∀ i, w (u i) = w (u 3) := fun i =>
    mapEqOfSubLtSubNegEqAddEq w (neZeroIffZeroLtIffLt S d (hN i))
  have hU : w (u 3) ≠ 0 := w.ne_zero_iff.mpr (hNeInProof 3)
  have hrel : u 0 * C + u 1 * A + u 2 * B = 0 := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hu.eq
      rwa [Fin.sum_univ_four] at this
    have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
    have hDi : ∀ i, D (u i) = subringIdentity D (u i) * u i := fun i => by
      unfold subringIdentity
      rw [div_mul_cancel₀ _ (hNeInProof i)]
    rw [hAEqAdd, hBdefImpl, hCdef, subringIdentityIdentity_39 D (hNeInProof 0) (hNeInProof 3),
      subringIdentityIdentity_39 D (hNeInProof 1) (hNeInProof 3), subringIdentityIdentity_39 D (hNeInProof 2) (hNeInProof 3)]
    linear_combination hD - hDi 0 - hDi 1 - hDi 2 - hDi 3 - subringIdentity D (u 3) * hsum
  have hα : finsuppStrictBound A ≠ 0 := finsuppStrictBound.ne_zero_iff.mpr hA0Impl
  have hτ2 : finsuppStrictBound (τ ^ 2 * A) = finsuppStrictBound A := by rw [map_mul, map_pow, inlInProof_57, one_pow, one_mul]
  have hB0 : finsuppStrictBound B = finsuppStrictBound A := by
    rw [← hτ2]
    exact finsuppStrictBound.map_eq_of_sub_lt (by rwa [hτ2])
  have hε : ∀ i, finsuppStrictBound ((u i + u 3) / u 3) < 1 := fun i => by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (finsuppStrictBound.ne_zero_iff.mpr (hNeInProof 3)))).mpr (hN i)
  have frameInProof_2 : A + B + C = (u 0 + u 3) / u 3 * C + (u 1 + u 3) / u 3 * A +
      (u 2 + u 3) / u 3 * B := by
    field_simp [hNeInProof 3]
    linear_combination -hrel
  have finsuppSingle_53 : ∀ i X β, finsuppStrictBound X ≤ β → β ≠ 0 → finsuppStrictBound ((u i + u 3) / u 3 * X) < β := by
    intro i X β hX hβ
    rw [map_mul]
    calc finsuppStrictBound ((u i + u 3) / u 3) * finsuppStrictBound X ≤ finsuppStrictBound ((u i + u 3) / u 3) * β := mul_le_mul_right hX _
      _ < β := mul_lt_of_lt_one_left (zero_lt_iff.mpr hβ) (hε i)
  have hAddEqBy_204 : ∀ β, finsuppStrictBound A ≤ β → finsuppStrictBound C ≤ β → finsuppStrictBound (A + B + C) < β := by
    intro β indepInProof_49 hMvPolynomialEqPolynomial
    have hβ : β ≠ 0 := ne_bot_of_le_ne_bot hα indepInProof_49
    rw [frameInProof_2]
    refine lt_of_le_of_lt (finsuppStrictBound.map_add _ _) (max_lt (lt_of_le_of_lt (finsuppStrictBound.map_add _ _)
      (max_lt (finsuppSingle_53 0 C β hMvPolynomialEqPolynomial hβ) (finsuppSingle_53 1 A β indepInProof_49 hβ))) (finsuppSingle_53 2 B β (hB0 ▸ indepInProof_49) hβ))
  have hC0Impl : finsuppStrictBound C ≤ finsuppStrictBound A := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := hAddEqBy_204 (finsuppStrictBound C) hlt.le le_rfl
    have h2 : finsuppStrictBound (A + B) < finsuppStrictBound C :=
      lt_of_le_of_lt (finsuppStrictBound.map_add _ _) (max_lt hlt (hB0 ▸ hlt))
    have h3 : C = (A + B + C) - (A + B) := by ring
    have h4 := lt_of_le_of_lt (finsuppStrictBound.map_sub (A + B + C) (A + B)) (max_lt h1 h2)
    rw [← h3] at h4
    exact lt_irrefl _ h4
  have hByIdentity_82 : finsuppStrictBound (C + (1 + τ ^ 2) * A) < finsuppStrictBound A := by
    have h3 : C + (1 + τ ^ 2) * A = (A + B + C) - (B - τ ^ 2 * A) := by ring
    rw [h3]
    exact lt_of_le_of_lt (finsuppStrictBound.map_sub _ _) (max_lt (hAddEqBy_204 _ le_rfl hC0Impl) hR)
  have valuationInProof_91 : w τ = 1 := by
    have hAlgebraMapDistinct_5 : τ ≠ 0 := by
      rintro rfl
      simp at inlInProof_57
    apply le_antisymm
    · exact aLeB_26 (w.ne_zero_iff.mpr hAlgebraMapDistinct_5) one_ne_zero
        (by rw [hw, S.size, inlInProof_57]) (by rw [primrecSuccIdentity_208.2]; omega)
    · exact aLeB_26 one_ne_zero (w.ne_zero_iff.mpr hAlgebraMapDistinct_5)
        (by rw [hw, S.size, inlInProof_57]) (by rw [primrecSuccIdentity_208.2]; omega)
  have hAddIdentity_391 : w (τ + 1) = 1 := by
    have hne1 : τ + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hτ1
      exact zero_ne_one hτ1
    apply le_antisymm
    · calc w (τ + 1) ≤ max (w τ) (w 1) := w.map_add _ _
        _ = 1 := by rw [valuationInProof_91, map_one, max_self]
    · exact aLeB_26 one_ne_zero (w.ne_zero_iff.mpr hne1)
        (by rw [hw, S.size, hτ1]) (by rw [primrecSuccIdentity_208.2]; omega)
  have h2InProof_3 : w 2 < 1 := by
    have h := neZeroIffZeroLtIffLt S d (x := 2) (y := 1) (by simpa using S.small)
    rwa [map_one] at h
  have hsq : w (1 + τ ^ 2) = 1 := by
    have h4 : w ((τ + 1) ^ 2) = 1 := by rw [map_pow, hAddIdentity_391, one_pow]
    rw [← h4]
    apply w.map_eq_of_sub_lt
    have h3 : 1 + τ ^ 2 - (τ + 1) ^ 2 = -(2 * τ) := by ring
    rw [h3, w.map_neg, map_mul, valuationInProof_91, mul_one, h4]
    exact h2InProof_3
  have hM : w A ≠ 0 := w.ne_zero_iff.mpr hA0Impl
  have hBd : w B = w A := by
    have h5 : w (τ ^ 2 * A) = w A := by rw [map_mul, map_pow, valuationInProof_91, one_pow, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5]; exact neZeroIffZeroLtIffLt S d hR)
  have carrierInProof_16 : w C = w A := by
    have h5 : w (-((1 + τ ^ 2) * A)) = w A := by rw [w.map_neg, map_mul, hsq, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5, sub_neg_eq_add]; exact neZeroIffZeroLtIffLt S d hByIdentity_82)
  have hΔ : ∀ i, w (subringIdentity D (u i / u 3)) ≤ w A := by
    intro i
    fin_cases i
    · exact carrierInProof_16.le
    · exact le_rfl
    · exact hBd.le
    · simp [subringIdentity, div_self (hNeInProof 3)]
  have hallImpl : ∀ a b, w (subringIdentity D (u a / u b)) ≤ w A := by
    intro a b
    have h6Impl : subringIdentity D (u a / u b) = subringIdentity D (u a / u 3) - subringIdentity D (u b / u 3) := by
      rw [subringIdentityIdentity_39 D (hNeInProof a) (hNeInProof b), subringIdentityIdentity_39 D (hNeInProof a) (hNeInProof 3),
        subringIdentityIdentity_39 D (hNeInProof b) (hNeInProof 3)]
      ring
    rw [h6Impl]
    exact le_trans (w.map_sub _ _) (max_le (hΔ a) (hΔ b))
  have hep : Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ w A ^ 7 := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    rw [arithmeticEqSubringIdentity_2 D w u hU hUdImpl]
    exact pow_le_pow_left' (hallImpl _ _) 7
  have dirInProof_13 : ∀ k, w (toFunInvFun i u k) = w (u 3) := fun k => hUdImpl _
  have hnn : w A ^ 7 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    rw [arithmeticEqSubringIdentity_2 D w (toFunInvFun i u) hU dirInProof_13, arithmeticEqSubringIdentity_2 D w (toFunInvFun i u) hU dirInProof_13]
    simp only [toFunInvFun, Function.comp_apply]
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 2 = 2 := by decide
      have e3Impl : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 3 = 3 := by decide
      simp only [e2, e3Impl]
      exact le_max_of_le_right (pow_le_pow_left' hBd.ge 7)
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 2 = 1 := by decide
      have e3Impl : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 3 = 3 := by decide
      simp only [e2, e3Impl]
      exact le_max_right _ _
    · have e0 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 0 = 0 := by decide
      have e1 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 1 = 3 := by decide
      simp only [e0, e1]
      exact le_max_of_le_left (pow_le_pow_left' carrierInProof_16.ge 7)
  exact absurd hd (not_lt.mpr (le_trans hep hnn))

theorem primrecSuccIdentity_234 : primrecSucc (1 : Γ) = 0 ∧ logLeNatAbs (1 : Γ) = 0 := by
  constructor <;> simp [primrecSucc, logLeNatAbs] <;> rfl

theorem primrecSuccIff_15 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') :
    γ ≤ γ' ↔ primrecSucc γ' ≤ primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem primrecSuccNonneg_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (τ : F) (hτ : S.finsuppStrictBound τ = 1) (hτ1 : S.finsuppStrictBound (τ + 1) = 1) (d : S.Dir) :
    (0 < primrecSucc (S.w d τ) → primrecSucc (S.w d (τ + 1)) = 0) ∧
    (primrecSucc (S.w d τ) < 0 → primrecSucc (S.w d (τ + 1)) = primrecSucc (S.w d τ)) ∧
    (primrecSucc (S.w d τ) = 0 → 0 ≤ primrecSucc (S.w d (τ + 1))) := by
  obtain ⟨oneMemPow, -⟩ := primrecSuccIdentity_234
  have n0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have n1 : τ + 1 ≠ 0 := by
    intro h
    rw [h] at hτ1
    simp at hτ1
  have a0 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).2 n0
  have a1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).2 n1
  have e1 : S.w d 1 = 1 := Valuation.map_one _
  have analyticAtInProof : logLeNatAbs (S.w d τ) = logLeNatAbs 1 := by rw [S.size, hτ]
  have l1 : logLeNatAbs (S.w d (τ + 1)) = logLeNatAbs 1 := by rw [S.size, hτ1]
  have c0 := primrecSuccIff_15 a0 one_ne_zero analyticAtInProof
  have hValueNonneg_32 := primrecSuccIff_15 one_ne_zero a0 analyticAtInProof.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt : S.w d τ < S.w d 1 := by
      rw [e1]
      refine lt_of_le_of_ne (c0.2 (by omega)) (fun e => ?_)
      rw [e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_right _ hlt, e1, oneMemPow]
  · have hlt : S.w d 1 < S.w d τ := by
      rw [e1]
      refine lt_of_le_of_ne (hValueNonneg_32.2 (by omega)) (fun e => ?_)
      rw [← e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_left _ hlt]
  · have hle : S.w d (τ + 1) ≤ 1 := Valuation.map_add_le _ (c0.2 (by omega)) e1.le
    have := (primrecSuccIff_15 a1 one_ne_zero l1).1 hle
    omega

theorem primrecSuccIdentity_158 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a τ : F) (hτ : S.finsuppStrictBound τ = 1) (hτ1 : S.finsuppStrictBound (τ + 1) = 1) (d : S.Dir) :
    98 * (primrecSucc (S.w d a) + 2 * min 0 (primrecSucc (S.w d τ))) + 56 * lamIdentityBlockSize S τ d =
        98 * primrecSucc (S.w d a) + 56 * primrecSucc (S.w d τ) + 56 * primrecSucc (S.w d (τ + 1)) -
          28 * max 0 (-primrecSucc (S.w d τ)) ∧
      lamIdentityBlockSize S τ d = primrecSucc (S.w d τ) + primrecSucc (S.w d (τ + 1)) + 3 * max 0 (-primrecSucc (S.w d τ)) ∧
      0 ≤ lamIdentityBlockSize S τ d := by
  obtain ⟨h1, h2, h3⟩ := primrecSuccNonneg_12 S τ hτ hτ1 d
  simp only [lamIdentityBlockSize]
  omega

theorem supportLePrimrecSucc {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a τ : F) (hτ : S.finsuppStrictBound τ = 1) (hτ1 : S.finsuppStrictBound (τ + 1) = 1) :
    (Function.support fun d => 98 * (primrecSucc (S.w d a) + 2 * min 0 (primrecSucc (S.w d τ))) + 56 * lamIdentityBlockSize S τ d).Finite ∧
    ∑ᶠ d, (98 * (primrecSucc (S.w d a) + 2 * min 0 (primrecSucc (S.w d τ))) + 56 * lamIdentityBlockSize S τ d) ≤ 0 ∧
    (∑ᶠ d, (98 * (primrecSucc (S.w d a) + 2 * min 0 (primrecSucc (S.w d τ))) + 56 * lamIdentityBlockSize S τ d) = 0 →
      ∀ d, lamIdentityBlockSize S τ d = 0) := by
  have hT : ({d | primrecSucc (S.w d a) ≠ 0} ∪ {d | primrecSucc (S.w d τ) ≠ 0} ∪
      {d | primrecSucc (S.w d (τ + 1)) ≠ 0}).Finite := ((S.fin a).union (S.fin τ)).union (S.fin _)
  have key := primrecSuccIdentity_158 S a τ hτ hτ1
  have out : ∀ d, d ∉ hT.toFinset → primrecSucc (S.w d a) = 0 ∧ primrecSucc (S.w d τ) = 0 ∧
      primrecSucc (S.w d (τ + 1)) = 0 := by
    intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have sub : ∀ g : S.Dir → ℤ, (∀ d, primrecSucc (S.w d a) = 0 → primrecSucc (S.w d τ) = 0 →
      primrecSucc (S.w d (τ + 1)) = 0 → g d = 0) → ∑ᶠ d, g d = ∑ d ∈ hT.toFinset, g d := by
    intro g hg
    refine finsum_eq_sum_of_support_subset g (fun d hd => ?_)
    by_contra hn
    obtain ⟨e1, e2, e3Impl⟩ := out d hn
    exact hd (hg d e1 e2 e3Impl)
  have mulBoundInProof : ∑ d ∈ hT.toFinset, primrecSucc (S.w d a) = 0 := by
    rw [← sub _ fun d h _ _ => h]
    exact S.sum a
  have st : ∑ d ∈ hT.toFinset, primrecSucc (S.w d τ) = 0 := by
    rw [← sub _ fun d _ h _ => h]
    exact S.sum τ
  have intermediateFieldEqSubmodule : ∑ d ∈ hT.toFinset, primrecSucc (S.w d (τ + 1)) = 0 := by
    rw [← sub _ fun d _ _ h => h]
    exact S.sum (τ + 1)
  have hm : 0 ≤ ∑ d ∈ hT.toFinset, max 0 (-primrecSucc (S.w d τ)) :=
    Finset.sum_nonneg fun d _ => le_max_left _ _
  have hf : ∑ᶠ d, (98 * (primrecSucc (S.w d a) + 2 * min 0 (primrecSucc (S.w d τ))) + 56 * lamIdentityBlockSize S τ d) =
      -28 * ∑ d ∈ hT.toFinset, max 0 (-primrecSucc (S.w d τ)) := by
    rw [sub]
    · rw [Finset.sum_congr rfl fun d _ => (key d).1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mulBoundInProof, st, intermediateFieldEqSubmodule]
      ring
    · intro d h1 h2 h3
      have := key d
      omega
  have hk : ∑ d ∈ hT.toFinset, lamIdentityBlockSize S τ d = 3 * ∑ d ∈ hT.toFinset, max 0 (-primrecSucc (S.w d τ)) := by
    rw [Finset.sum_congr rfl fun d _ => (key d).2.1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, st, intermediateFieldEqSubmodule]
    ring
  refine ⟨?_, ?_, fun h0 d => ?_⟩
  · refine hT.subset fun d hd => ?_
    by_contra hn
    have hn' : d ∉ hT.toFinset := by simpa using hn
    obtain ⟨e1, e2, e3Impl⟩ := out d hn'
    have := key d
    exact hd (by simp only; omega)
  · rw [hf]
    omega
  · by_cases hd : d ∈ hT.toFinset
    · have hs : ∑ d ∈ hT.toFinset, lamIdentityBlockSize S τ d = 0 := by
        rw [hf] at h0
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => (key d).2.2).1 hs d hd
    · obtain ⟨e1, e2, e3Impl⟩ := out d hd
      have := key d
      omega

end smallInProof_5

theorem smallInProof_5 : LocPointCondition_2 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF finrankLog_3 hZImpl hO
  have hS : smallInProof_5.UltrafilterTendstoTendstoCharZero u S q0 q := ⟨hL, hu, hB, hF0, hF, finrankLog_3, hZImpl, hO⟩
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hA := smallInProof_5.powLtMax hS
  obtain ⟨hP, X, hX, hn⟩ := smallInProof_5.subringIdentityBound_30 D u S.finsuppStrictBound S.δ0 q0 hL hu h2 S.subgroupEquivIdentity hF0 hO
  have hC := smallInProof_5.univSupLeMax_2 D u S.finsuppStrictBound S.δ0 q0 hL hu h2 S.subgroupEquivIdentity hF0 hO
  obtain ⟨hJImpl, hH⟩ := smallInProof_5.jLePow_3 S.finsuppStrictBound _ X _ _ _ _ hP hX hn hC hA
  have hτ := smallInProof_5.subringIdentity_47 hS X hX hH
  obtain ⟨hfin, hsum, hzeroImpl⟩ := smallInProof_5.supportLePrimrecSucc S (subringIdentity D (u 1 / u 3)) (X / subringIdentity D (u 1 / u 3))
    hτ.2.2.1 hτ.2.2.2
  have hk0Impl : ∀ d, 0 ≤ smallInProof_5.lamIdentityBlockSize S (X / subringIdentity D (u 1 / u 3)) d :=
    fun d => le_max_of_le_left (le_max_left _ _)
  have equationInProof : ∀ d, valuationIdentity_5 u S d ≤ 98 * (primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) +
      2 * min 0 (primrecSucc (S.w d (X / subringIdentity D (u 1 / u 3))))) +
      56 * smallInProof_5.lamIdentityBlockSize S (X / subringIdentity D (u 1 / u 3)) d := by
    intro d
    have e := smallInProof_5.primrecSuccIdentity_29 hS hτ d
    have k := hk0Impl d
    by_cases hz : NonnegativeMaxNonnegativeCondition D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      fin_cases i
      · have := smallInProof_5.valuationIdentityLePrimrecSucc hS hτ hJImpl d hi
        omega
      · have := smallInProof_5.valuationIdentityLePrimrecSucc_2 hS hτ hJImpl d hi
        omega
      · have := smallInProof_5.valuationIdentityLePrimrecSucc_3 hS hτ hJImpl d hi
        omega
    · have := smallInProof_5.valuationIdentityLePrimrecSucc_4 hS hJImpl d hz
      omega
  refine ⟨⟨_, hfin, equationInProof, hsum⟩, fun hflatImpl d hz => ?_⟩
  have rEqZero : ∀ d, 0 ≤ 98 * (primrecSucc (S.w d (subringIdentity D (u 1 / u 3))) +
      2 * min 0 (primrecSucc (S.w d (X / subringIdentity D (u 1 / u 3))))) +
      56 * smallInProof_5.lamIdentityBlockSize S (X / subringIdentity D (u 1 / u 3)) d :=
    fun d => (hflatImpl d) ▸ equationInProof d
  have h0 := hzeroImpl (le_antisymm hsum (finsum_nonneg rEqZero)) d
  obtain ⟨i, hi⟩ := hz
  have := smallInProof_5.valuePos_238 hS hτ d i hi
  omega

end Arithmetic.LevelSeven
