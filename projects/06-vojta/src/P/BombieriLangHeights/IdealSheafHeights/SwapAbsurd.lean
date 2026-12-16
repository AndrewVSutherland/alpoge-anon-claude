module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.OneLeBound2
public import P.VarietiesOverNumberFields.RegularFunctions.OneLeBound
public import P.VarietiesOverNumberFields.RegularFunctions.XMemRegAt

@[expose] public section

namespace Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticCondition_33
open Variety Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.ArithmeticCondition_33

section Norms
variable {F : Type} [Field F] [NumberField F]

private theorem finsuppLeM (hL : NumberFieldPlaceCondition) (w : Place F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have hpowImpl : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc hpowImpl)

private theorem boundBound_9 (hL : NumberFieldPlaceCondition) (w : Place F) {m n : ℕ} (N : Fin m → Fin n → ℕ+)
    (i : Fin m) (j : Fin n) : w.bound (N i j) ≤ w.bound (∏ i, ∏ j, N i j) :=
  (boundBound_3 hL w (N i) j).trans (boundBound_3 hL w (fun i => ∏ j, N i j) i)

private theorem normLeBound_6 (hL : NumberFieldPlaceCondition) (w : Place F) {n m : ℕ} (u : Fin n → F) (v : Fin m → F)
    (c : Fin n → Fin m → F) (B : ℕ+) (hc : ∀ i j, w.norm (c i j) ≤ w.bound B) (huv : ∀ i, u i = ∑ j, c i j * v j) :
    ⨆ i, w.norm (u i) ≤ w.bound (2 ^ m * B) * ⨆ j, w.norm (v j) := by
  have hS : 0 ≤ ⨆ j, w.norm (v j) := Real.iSup_nonneg fun j => ((hL F).1 w (v j) 0).2.2.1
  have hB : 0 ≤ w.bound B := zero_le_one.trans ((hL F).2.1 w B 1).1
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS)
  rw [huv i, ((hL F).2.1 w (2 ^ m) B).2.1, boundIdentity hL, mul_assoc]
  refine finsuppLeM hL w _ _ (mul_nonneg hB hS) fun j => ?_
  rw [((hL F).1 w _ _).1]
  exact mul_le_mul (hc i j) (le_ciSup (Finite.bddAbove_range fun j => w.norm (v j)) j) ((hL F).1 w _ 0).2.2.1 hB

private theorem logBound_629 (hL : NumberFieldPlaceCondition) (w : Place F) {l S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    {A B B' : ℕ+} (hA : |l + Real.log S'| ≤ Real.log (w.bound A)) (h₁ : S ≤ w.bound B * S')
    (h₂ : S' ≤ w.bound B' * S) : |l + Real.log S| ≤ Real.log (w.bound (A * B * B')) := by
  have hb : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have hNeInProof : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hb N)).ne'
  rw [((hL F).2.1 w (A * B) B').2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (hNeInProof A) (hNeInProof B)) (hNeInProof B'),
    Real.log_mul (hNeInProof A) (hNeInProof B)]
  have hBallEqMemBallSelf := Real.log_nonneg (hb B)
  have hLogNonnegIdentity_7 := Real.log_nonneg (hb B')
  rcases hS.eq_or_lt with rfl | hpos
  · have h0 : S' = 0 := le_antisymm (by simpa using h₂) hS'
    subst h0
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]
  · have injectivePos_2 : 0 < S' := by
      refine lt_of_le_of_ne hS' fun h0 => ?_
      rw [← h0, mul_zero] at h₁
      linarith
    have l₁ : Real.log S ≤ Real.log (w.bound B) + Real.log S' := by
      rw [← Real.log_mul (hNeInProof B) injectivePos_2.ne']
      exact Real.log_le_log hpos h₁
    have l₂ : Real.log S' ≤ Real.log (w.bound B') + Real.log S := by
      rw [← Real.log_mul (hNeInProof B') hpos.ne']
      exact Real.log_le_log injectivePos_2 h₂
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]

end Norms

variable {k : Type} [Field k] {V : Variety k}

private theorem singleSingleApplyMem {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : RegAtCondition_2 Y U h) {x : V.X} (hx : x ∈ U.1) (i : Fin n) : h i ∈ affineOpensIdeal Y x := by
  classical
  refine (hh x hx (h i)).2 ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rw [Pi.single_apply]
  split_ifs
  exacts [(localRingImpl x).one_mem, (localRingImpl x).zero_mem]

private theorem regAt_7 {Y : V.X.IdealSheafData} {x : V.X} {f : V.K} (hf : f ∈ affineOpensIdeal Y x) :
    RegAt x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

private theorem derivationEqAlgebraMap {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {n m : ℕ} {h : Fin n → V.K}
    {h' : Fin m → V.K} (hh : RegAtCondition_2 Y U h) (hh' : RegAtCondition_2 Y U' h') {x : V.X} (hx : x ∈ U.1)
    (hx' : x ∈ U'.1) : ∃ C : Fin n → Fin m → V.K, (∀ i j, RegAt x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * h' j := by
  choose C hC hsum using fun i => (hh' x hx' (h i)).1 (singleSingleApplyMem hh hx i)
  exact ⟨C, hC, hsum⟩

end Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticCondition_33

namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open Variety Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.ArithmeticCondition_33 Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticCondition_33

theorem swapAbsurd : ArithmeticCondition_33 := by
  intro hL hB _ k _ _ V Y l U n h s t hW hh ht N
  by_cases hNeInProof : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ hNeInProof⟩
  choose ExpSymMatrixCondition_2 casesZero hx mvPolynomialBound_2 matrixAddBoundGt hxU hhx htx isIntegralInProof_183 using hW
  have hcoefImpl : ∀ x, ∃ (C : Fin n → Fin (casesZero x) → V.K) (D : Fin (casesZero x) → Fin n → V.K), x ∈ U.1 →
      ((∀ i j, RegAt x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * hx x j) ∧
      ((∀ j i, RegAt x (D j i)) ∧ ∀ j, hx x j = ∑ i, D j i * h i) := by
    intro x
    by_cases hxUImpl : x ∈ U.1
    · obtain ⟨C, hC⟩ := derivationEqAlgebraMap hh (hhx x) hxUImpl (hxU x)
      obtain ⟨D, hD⟩ := derivationEqAlgebraMap (hhx x) hh (hxU x) hxUImpl
      exact ⟨C, D, fun _ => ⟨hC, hD⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hxUImpl⟩
  choose C D hCD using hcoefImpl
  have hO : ∀ x, ∃ O : V.X.Opens, x ∈ O ∧ O ≤ (ExpSymMatrixCondition_2 x).1 ∧ (x ∈ U.1 → ∀ y ∈ O,
      (∀ i j, RegAt y (C x i j)) ∧ ∀ j i, RegAt y (D x j i)) := by
    intro x
    by_cases hxUImpl : x ∈ U.1
    · obtain ⟨O₁, h₁, withBoundary_2⟩ := xMemRegAt (fun p : Fin n × Fin (casesZero x) => C x p.1 p.2)
        fun p => (hCD x hxUImpl).1.1 p.1 p.2
      obtain ⟨O₂, h₂, withBoundary_3⟩ := xMemRegAt (fun p : Fin (casesZero x) × Fin n => D x p.1 p.2)
        fun p => (hCD x hxUImpl).2.1 p.1 p.2
      exact ⟨O₁ ⊓ O₂ ⊓ (ExpSymMatrixCondition_2 x).1, ⟨⟨h₁, h₂⟩, hxU x⟩, inf_le_right,
        fun _ y hy => ⟨fun i j => withBoundary_2 y hy.1.1 (i, j), fun j i => withBoundary_3 y hy.1.2 (j, i)⟩⟩
    · exact ⟨(ExpSymMatrixCondition_2 x).1, hxU x, le_rfl, fun h' => absurd h' hxUImpl⟩
  choose O hxO hOU boundInProof_13 using hO
  obtain ⟨m, xa, g, c, hxa, hreg, hsum, hpowImpl⟩ := regAtMembership_2 U O hNeInProof fun x _ => hxO x
  obtain ⟨M, hM⟩ := oneLeBound_2 hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have iteratedPreimage : ∀ (a : Fin m) (f : V.K), (∀ y ∈ U.1, y ∈ O (xa a) → RegAt y f) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F), P.pt ∈ U.1 →
        RegAt P.pt f → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value (g a)) →
          w.norm (P.value f) ≤ w.bound N' := by
    intro a f hf
    obtain ⟨e, he⟩ := hpowImpl a f hf
    exact oneLeBound_3 hL hB ht (fun y hy => (hreg a y hy).1) he N M
  have hRegAtEqSubsetAdjoin : ∀ x (j : Fin (mvPolynomialBound_2 x)), ∀ y ∈ (ExpSymMatrixCondition_2 x).1, RegAt y (matrixAddBoundGt x j) := fun x j =>
    (htx x (matrixAddBoundGt x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose NT cardInProof_125 using fun a (j : Fin (mvPolynomialBound_2 (xa a))) =>
    iteratedPreimage a (matrixAddBoundGt (xa a) j) fun y _ hy => hRegAtEqSubsetAdjoin _ j y (hOU _ hy)
  choose setoidSmul hNCImpl using fun a (i : Fin n) (j : Fin (casesZero (xa a))) =>
    iteratedPreimage a (C (xa a) i j) fun y _ hy => (boundInProof_13 _ (hxa a) y hy).1 i j
  choose PolynomialEvalCondition transcendentalZMod using fun a (j : Fin (casesZero (xa a))) (i : Fin n) =>
    iteratedPreimage a (D (xa a) j i) fun y _ hy => (boundInProof_13 _ (hxa a) y hy).2 j i
  choose submonoidInProof_7 hNW using fun a => isIntegralInProof_183 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, submonoidInProof_7 a * (2 ^ casesZero (xa a) * ∏ i, ∏ j, setoidSmul a i j) * (2 ^ n * ∏ j, ∏ i, PolynomialEvalCondition a j i),
    fun F _ _ _ P w hPU hPY hEvalGtElim => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w hPU hEvalGtElim
  have hga : IsUnitAt P.pt (g a) := by
    refine P.valueIff.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hMulIdentity_11 : P.pt ∈ O (xa a) := (hreg a P.pt hPU).2.2 hga
  have hPx : P.pt ∈ (ExpSymMatrixCondition_2 (xa a)).1 := hOU _ hMulIdentity_11
  have hWa := hNW a F P w hPx hPY fun j =>
    (cardInProof_125 a j F P w hPU (hRegAtEqSubsetAdjoin _ j _ hPx) hEvalGtElim ha).trans (boundBound_3 hL w (NT a) j)
  have scaleInProof_5 := (boundInProof_13 _ (hxa a) _ hMulIdentity_11).1
  have polynomialInProof_117 := (boundInProof_13 _ (hxa a) _ hMulIdentity_11).2
  have hRenameIdentity_2 : ∀ i, RegAt P.pt (h i) := fun i =>
    regAt_7 (singleSingleApplyMem hh hPU i)
  have hRegAtIdentity : ∀ j, RegAt P.pt (hx (xa a) j) := fun j =>
    regAt_7 (singleSingleApplyMem (hhx _) hPx j)
  have h₁ := normLeBound_6 hL w (fun i => P.value (h i)) (fun j => P.value (hx (xa a) j))
    (fun i j => P.value (C (xa a) i j)) (∏ i, ∏ j, setoidSmul a i j)
    (fun i j => (hNCImpl a i j F P w hPU (scaleInProof_5 i j) hEvalGtElim ha).trans (boundBound_9 hL w (setoidSmul a) i j))
    fun i => by
      rw [(hCD _ (hxa a)).1.2 i, valueIdentity_4 P _ fun j => (localRingImpl P.pt).mul_mem (scaleInProof_5 i j) (hRegAtIdentity j)]
      exact Finset.sum_congr rfl fun j _ => P.mulDistinct (scaleInProof_5 i j) (hRegAtIdentity j)
  have h₂ := normLeBound_6 hL w (fun j => P.value (hx (xa a) j)) (fun i => P.value (h i))
    (fun j i => P.value (D (xa a) j i)) (∏ j, ∏ i, PolynomialEvalCondition a j i)
    (fun j i => (transcendentalZMod a j i F P w hPU (polynomialInProof_117 j i) hEvalGtElim ha).trans (boundBound_9 hL w (PolynomialEvalCondition a) j i))
    fun j => by
      rw [(hCD _ (hxa a)).2.2 j, valueIdentity_4 P _ fun i => (localRingImpl P.pt).mul_mem (polynomialInProof_117 j i) (hRenameIdentity_2 i)]
      exact Finset.sum_congr rfl fun i _ => P.mulDistinct (polynomialInProof_117 j i) (hRenameIdentity_2 i)
  have honeImpl : 1 ≤ w.bound (submonoidInProof_7 a * (2 ^ casesZero (xa a) * ∏ i, ∏ j, setoidSmul a i j) * (2 ^ n * ∏ j, ∏ i, PolynomialEvalCondition a j i)) :=
    ((hL F).2.1 w _ 1).1
  exact (logBound_629 hL w (Real.iSup_nonneg fun i => ((hL F).1 w _ 0).2.2.1)
    (Real.iSup_nonneg fun j => ((hL F).1 w _ 0).2.2.1) hWa h₁ h₂).trans
    (Real.log_le_log (one_pos.trans_le honeImpl) (boundBound_3 hL w
      (fun a => submonoidInProof_7 a * (2 ^ casesZero (xa a) * ∏ i, ∏ j, setoidSmul a i j) * (2 ^ n * ∏ j, ∏ i, PolynomialEvalCondition a j i)) a))

end Arithmetic.CompleteVarieties.IdealSheafHeights
