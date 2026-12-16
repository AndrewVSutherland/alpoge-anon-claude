module
public import P.DiophantineApplications.FunctionSizeBounds.RangeNatDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.Curves.OfAdjoinSimpleEqTopTraceTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section CoeffCondition
variable {F : Type} [Field F] [NumberField F]

def CorollariesCurvesCondition_20 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  NatDegreeCoeffCondition_15 p (G^[k] g) (G^[k] g * (1 + H))

def CorollariesCurvesCondition_22 (G : ℕ → ℕ) (g k : ℕ) (H : ℝ) (A : F[X][X]) : Prop :=
  NatDegreeCoeffCondition_14 A (G^[k] g) (G^[k] g) (G^[k] g * (1 + H))

variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

theorem mulLeMulOfNonnegRight_6 (hH : 0 ≤ H) {p : F[X]} {D k X : ℕ} {c : ℝ} (h : NatDegreeCoeffCondition_15 p D c)
    (hD : D ≤ G^[k] g) (hX : X ≤ G^[k] g) (hc : c ≤ X * (1 + H)) : CorollariesCurvesCondition_20 G g k H p :=
  corollariesCurves_11 h hD (hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (by linarith)))

theorem corollariesCurves_18 (hH : 0 ≤ H) {A : F[X][X]} {algebraMapIdentity_8 Dt k X : ℕ} {c : ℝ}
    (h : NatDegreeCoeffCondition_14 A algebraMapIdentity_8 Dt c) (hDy : algebraMapIdentity_8 ≤ G^[k] g) (hDt : Dt ≤ G^[k] g) (hX : X ≤ G^[k] g)
    (hc : c ≤ X * (1 + H)) : CorollariesCurvesCondition_22 G g k H A :=
  ⟨h.1.trans hDy, fun i => mulLeMulOfNonnegRight_6 hH (h.2 i) hDt hX hc⟩

theorem leRfl_17 (hG : ValuationCondition G) (hH : 0 ≤ H) {p : F[X]} {k k' : ℕ}
    (h : CorollariesCurvesCondition_20 G g k H p) (hk : k ≤ k') : CorollariesCurvesCondition_20 G g k' H p :=
  mulLeMulOfNonnegRight_6 hH h (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem leRfl_19 (hG : ValuationCondition G) (hH : 0 ≤ H) {A : F[X][X]} {k k' : ℕ}
    (h : CorollariesCurvesCondition_22 G g k H A) (hk : k ≤ k') : CorollariesCurvesCondition_22 G g k' H A :=
  corollariesCurves_18 hH h (hG.up le_rfl hk) (hG.up le_rfl hk) (hG.up le_rfl hk) le_rfl

theorem addLePow_174 (hG : ValuationCondition G) {k x : ℕ} (hx : x ≤ G^[k] g) : x + 1 ≤ G^[k + 1] g :=
  le_trans (by simp) (hG.powBoundInProof_33 (i := k) (b := g) (x := x + 1) (y := 1) (by omega)
    (by omega))

theorem addLePow_165 (hG : ValuationCondition G) {k x : ℕ} (hx : x ≤ G^[k] g) :
    2 * x + 4 ≤ G^[k + 1] g :=
  le_trans (by nlinarith) (hG.powBoundInProof_33 (i := k) (b := g) (x := x + 2) (y := 2) (by omega)
    (by omega))

theorem leRfl_21 (hG : ValuationCondition G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : CorollariesCurvesCondition_20 G g k H p) (hq : CorollariesCurvesCondition_20 G g k H q) : CorollariesCurvesCondition_20 G g (k + 1) H (p - q) := by
  refine mulLeMulOfNonnegRight_6 hH (natDegreeSubLeMaxLe hp hq) (hG.up le_rfl (by omega))
    (addLePow_165 hG le_rfl) ?_
  push_cast
  nlinarith

theorem leRflAddMem_3 (hG : ValuationCondition G) (hH : 0 ≤ H) {p q : F[X]} {k : ℕ}
    (hp : CorollariesCurvesCondition_20 G g k H p) (hq : CorollariesCurvesCondition_20 G g k H q) : CorollariesCurvesCondition_20 G g (k + 2) H (p * q) := by
  have h1 := addLePow_165 hG (g := g) (k := k) le_rfl
  have h2 := addLePow_174 hG (g := g) (k := k) le_rfl
  refine mulLeMulOfNonnegRight_6 hH (cNonnegHc_2 hp hq) ?_ (hG.mulLeMax h1 h2) ?_
  · exact hG.up (hG.add_memInProof le_rfl le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem leRflAddMem_4 (hG : ValuationCondition G) (hH : 0 ≤ H) {p : F[X]} {k n : ℕ}
    (hn : n ≤ G^[k] g) (hp : CorollariesCurvesCondition_20 G g k H p) : CorollariesCurvesCondition_20 G g (k + 1) H ((n : F[X]) * p) := by
  refine mulLeMulOfNonnegRight_6 hH (mapNatCastNatDegreeCMulLe n hp) (hG.up le_rfl (by omega)) (hG.add_memInProof le_rfl hn) ?_
  push_cast
  nlinarith

theorem sumMembership_39 (hG : ValuationCondition G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι)
    (f : ι → F[X][X]) {k : ℕ} (hs : s.card ≤ G^[k] g)
    (h : ∀ i ∈ s, CorollariesCurvesCondition_22 G g k H (f i)) :
    CorollariesCurvesCondition_22 G g (k + 2) H (∑ i ∈ s, f i) := by
  refine corollariesCurves_18 hH (sumMemCard_3 s f h) (hG.up le_rfl (by omega)) (hG.up le_rfl (by omega))
    (hG.mulLeMax (hG.up hs (Nat.le_succ k)) (addLePow_174 hG le_rfl)) ?_
  push_cast
  have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
  calc (s.card : ℝ) * ((G^[k] g : ℕ) * (1 + H) + 1)
      ≤ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    _ = s.card * ((G^[k] g : ℕ) + 1) * (1 + H) := by ring

theorem cLePow_2 (hG : ValuationCondition G) {k c : ℕ} (hc : c ≤ 1000) : c ≤ G^[k + 2] g := by
  have h := hG.powBoundInProof_7 (G^[k] g)
  rw [← Function.iterate_add_apply, Nat.add_comm 2 k] at h
  omega

theorem prodMembership_10 (hG : ValuationCondition G) (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X])
    {k : ℕ} (hs : s.card ≤ G^[k] g) (h : ∀ i ∈ s, CorollariesCurvesCondition_20 G g k H (f i)) :
    CorollariesCurvesCondition_20 G g (k + 3) H (∏ i ∈ s, f i) := by
  have h1 := addLePow_165 hG (g := g) (k := k) le_rfl
  have h2 := addLePow_174 hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ s.card ≤ G^[k + 2] g := hG.derivIdealSheafIterate_pow_le h1 (hG.up hs (by omega))
  refine mulLeMulOfNonnegRight_6 hH (prodMemCard_5 s f (by positivity) h) ?_
    (hG.mulLeMax hp (hG.up h2 (by omega))) ?_
  · exact hG.up (hG.mulLeMax hs le_rfl) (by omega)
  · have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ s.card := by positivity
    push_cast
    have : ((G^[k] g : ℕ) : ℝ) * (1 + H) + 1 ≤ ((G^[k] g : ℕ) + 1) * (1 + H) := by nlinarith
    calc (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * ((G^[k] g : ℕ) * (1 + H) + 1)
        ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ s.card * (((G^[k] g : ℕ) + 1) * (1 + H)) :=
          mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring

theorem detLeSupportHouse (hG : ValuationCondition G) (hH : 0 ≤ H) {k r : ℕ} (hr : r ≤ G^[k] g) :
    r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) ≤ G^[k + 5] g ∧
      (r.factorial : ℝ) *
          ((2 * (G^[k] g : ℕ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1) ≤
        ((r.factorial * ((2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
  have h1 := addLePow_165 hG (g := g) (k := k) le_rfl
  have h2 := addLePow_174 hG (g := g) (k := k) le_rfl
  have hp : (2 * G^[k] g + 4) ^ r ≤ G^[k + 2] g := hG.derivIdealSheafIterate_pow_le h1 (hG.up hr (by omega))
  have h3 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) ≤ G^[k + 3] g :=
    hG.mulLeMax hp (hG.up h2 (by omega))
  have h4 : (2 * G^[k] g + 4) ^ r * (G^[k] g + 1) + 1 ≤ G^[k + 4] g :=
    hG.add_memInProof h3 (hG.up (cLePow_2 hG (k := k) (by norm_num)) (by omega))
  refine ⟨hG.mulLeMax (hG.up (hG.factorialLeExp hr) (by omega)) h4, ?_⟩
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (2 * (G^[k] g : ℕ) + 4) ^ r := by positivity
  have hf : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
  push_cast
  have : (2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1 ≤
      ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg hq hH, mul_nonneg (mul_nonneg hq h0) hH]
  calc (r.factorial : ℝ) *
        ((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ r.factorial *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) ^ r * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left this hf
    _ = _ := by ring

theorem detInProof_7 (hG : ValuationCondition G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, CorollariesCurvesCondition_20 G g k H (M i j)) :
    CorollariesCurvesCondition_20 G g (k + 5) H M.det := by
  obtain ⟨hb, hc⟩ := detLeSupportHouse hG hH (g := g) hr
  exact mulLeMulOfNonnegRight_6 hH (detFactorial M (by positivity) h)
    (hG.up (hG.mulLeMax hr le_rfl) (by omega)) hb hc

theorem adjugateInProof_5 (hG : ValuationCondition G) (hH : 0 ≤ H) {r k : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hr : r ≤ G^[k] g) (h : ∀ i j, CorollariesCurvesCondition_20 G g k H (M i j))
    (i j : Fin r) : CorollariesCurvesCondition_20 G g (k + 5) H (M.adjugate i j) := by
  obtain ⟨hb, hc⟩ := detLeSupportHouse hG hH (g := g) hr
  exact mulLeMulOfNonnegRight_6 hH (adjugateFactorial_2 M (by positivity) h i j)
    (hG.up (hG.mulLeMax hr le_rfl) (by omega)) hb hc

theorem leRflAddMem_5 (hG : ValuationCondition G) (hH : 0 ≤ H) {A B : F[X][X]} {k : ℕ}
    (hA : CorollariesCurvesCondition_22 G g k H A) (hB : CorollariesCurvesCondition_22 G g k H B) : CorollariesCurvesCondition_22 G g (k + 4) H (A * B) := by
  have h1 := addLePow_165 hG (g := g) (k := k) le_rfl
  have h2 := addLePow_174 hG (g := g) (k := k) le_rfl
  have h3 : (2 * G^[k] g + 4) * (G^[k] g + 1) + 1 ≤ G^[k + 3] g :=
    hG.add_memInProof (hG.up (hG.mulLeMax h1 h2) (by omega)) (cLePow_2 hG (by norm_num))
  have hd : G^[k] g + G^[k] g ≤ G^[k + 4] g := hG.up (hG.add_memInProof le_rfl le_rfl) (by omega)
  refine corollariesCurves_18 hH (cNonnegHc hA hB) hd hd
    (hG.mulLeMax (hG.up h1 (by omega)) h3) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  have e1 : ((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1 ≤ 2 * (G^[k] g : ℕ) + 4 := by linarith
  have e2 : (((G^[k] g : ℕ) : ℝ) + 1) *
      ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1
      ≤ ((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (((G^[k] g : ℕ) : ℝ) + (G^[k] g : ℕ) + 1) *
        ((((G^[k] g : ℕ) : ℝ) + 1) *
          ((G^[k] g : ℕ) * (1 + H) + (G^[k] g : ℕ) * (1 + H) + 1) + 1)
      ≤ (2 * ((G^[k] g : ℕ) : ℝ) + 4) *
          (((2 * ((G^[k] g : ℕ) : ℝ) + 4) * ((G^[k] g : ℕ) + 1) + 1) * (1 + H)) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem leRflAddMem_2 (hG : ValuationCondition G) (hH : 0 ≤ H) {p : F[X]} {A : F[X][X]} {k : ℕ}
    (hp : CorollariesCurvesCondition_20 G g k H p) (hA : CorollariesCurvesCondition_22 G g k H A) : CorollariesCurvesCondition_22 G g (k + 2) H (C p * A) := by
  have h1 := addLePow_165 hG (g := g) (k := k) le_rfl
  have h2 := addLePow_174 hG (g := g) (k := k) le_rfl
  refine corollariesCurves_18 hH (natDegreeCMulLeCoeffCMul hp hA) (hG.up le_rfl (by omega))
    (hG.up (hG.add_memInProof le_rfl le_rfl) (by omega)) (hG.mulLeMax h1 h2) ?_
  have h0 : (0 : ℝ) ≤ (G^[k] g : ℕ) := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]

theorem natDegreeHn (hG : ValuationCondition G) (hH : 0 ≤ H) {P A : F[X][X]} {k : ℕ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (hdegImpl : DegreeLe P g) (hP : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hA : CorollariesCurvesCondition_22 G g k H A) : CorollariesCurvesCondition_20 G g (k + 7) H (rangeNatDegree_6 P A) := by
  have hg : g ≤ G^[k] g := hG.bLePow k g
  have hnk : P.natDegree ≤ G^[k] g := hdegImpl.1.trans hg
  have h := natDegreeInProof_17 hm hn hdegImpl hP hH hA
  set N := G^[k] g with hN
  set n := P.natDegree with hn'
  have a1 : n + 1 ≤ G^[k + 3] g := hG.up (addLePow_174 hG hnk) (by omega)
  have a2 : N + 2 ≤ G^[k + 3] g := hG.up ((by omega : N + 2 ≤ 2 * N + 4).trans
    (addLePow_165 hG (g := g) (k := k) le_rfl)) (by omega)
  have a3 : (n + N) * g + 2 ≤ G^[k + 3] g :=
    hG.add_memInProof (hG.mulLeMax (hG.add_memInProof hnk le_rfl) (hG.up hg (by omega)))
      (cLePow_2 hG (k := k) (c := 2) (by norm_num))
  have a4Impl : (2 * g + 6) ^ (n + N) ≤ G^[k + 3] g := by
    have b1Impl : 2 * g + 6 ≤ G^[k + 2] g := (by omega : 2 * g + 6 ≤ 2 * (N + 1) + 4).trans
      (addLePow_165 hG (addLePow_174 hG le_rfl))
    exact hG.derivIdealSheafIterate_pow_le b1Impl (hG.up (hG.add_memInProof hnk le_rfl) (by omega))
  have hX : (n + 1) * (N + 2) * ((n + N) * g + 2) * (2 * g + 6) ^ (n + N) * (N + 2) ≤
      G^[k + 7] g :=
    hG.mulLeMax (hG.mulLeMax (hG.mulLeMax (hG.mulLeMax a1 a2) (hG.up a3 (by omega)))
      (hG.up a4Impl (by omega))) (hG.up a2 (by omega))
  refine mulLeMulOfNonnegRight_6 hH h ?_ hX ?_
  · exact hG.up (hG.add_memInProof (hG.up le_rfl (by omega)) (hG.mulLeMax (hG.add_memInProof hnk le_rfl)
      (hG.up hg (by omega)))) (by omega)
  · have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hc : (N : ℝ) * (1 + H) + H + 2 ≤ ((N : ℝ) + 2) * (1 + H) := by nlinarith
    have hq : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
        (2 * (g : ℝ) + 6) ^ (n + N) := by positivity
    calc ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          ((N : ℝ) * (1 + H) + H + 2)
        ≤ ((n : ℝ) + 1) * ((N : ℝ) + 2) * (((n : ℝ) + N) * g + 2) *
          (2 * (g : ℝ) + 6) ^ (n + N) *
          (((N : ℝ) + 2) * (1 + H)) := mul_le_mul_of_nonneg_left hc hq
      _ = _ := by push_cast; ring

theorem leRflAddMem_6 (hG : ValuationCondition G) (hH : 0 ≤ H) {D N Q : F[X]} {k : ℕ} (hD0 : D ≠ 0)
    (hD : CorollariesCurvesCondition_20 G g k H D) (hN : ∀ j, ht (N.coeff j) ≤ G^[k] g * (1 + H))
    (hQ : Q.natDegree ≤ G^[k] g) (hQMembership_2 : D * Q = N) : CorollariesCurvesCondition_20 G g (k + 5) H Q := by
  have h := natTrailingDegreeCoeff hD0 hD.2 hN hQ hQMembership_2
  set M := G^[k] g with hM
  have a1 : (M + 1) * (M + 1) ≤ G^[k + 2] g :=
    hG.mulLeMax (addLePow_174 hG le_rfl) (addLePow_174 hG le_rfl)
  have a2 : M + (M + 1) * (M + 1) + 1 ≤ G^[k + 4] g :=
    hG.add_memInProof (hG.add_memInProof (hG.up le_rfl (by omega)) a1) (cLePow_2 hG (k := k + 1) (by norm_num))
  have hX : 2 ^ M * (M + (M + 1) * (M + 1) + 1) ≤ G^[k + 5] g :=
    hG.mulLeMax (hG.up (hG.powLeExp (le_rfl : M ≤ G^[k] g)) (by omega)) a2
  refine mulLeMulOfNonnegRight_6 hH h (hG.up le_rfl (by omega)) hX ?_
  have h0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hc : (M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1 ≤
      ((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H) := by
    nlinarith [mul_nonneg h0 hH, mul_nonneg (mul_nonneg h0 h0) hH]
  calc (2 : ℝ) ^ M * ((M : ℝ) * (1 + H) + ((M : ℝ) + 1) * ((M : ℝ) * (1 + H) + 1) + 1)
      ≤ 2 ^ M * (((M : ℝ) + ((M : ℝ) + 1) * ((M : ℝ) + 1) + 1) * (1 + H)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by push_cast; ring

end CoeffCondition

end Corollaries.Curves.OfAdjoinSimpleEqTopTraceTheory
