import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.PointedCurveHeights.PointedCurveCells.ArithmeticGenus3

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl GenusImpl.PointedCurveCells.IterateZeroApplyMonotoneNatOfLeTheory

section Sequence
variable {A : Type} [CommRing A]

private def coeffTerminationBy_2 (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) : A :=
  if j < 4 * g + 2 ∨ g = 0 then v j else
    coeffTerminationBy_2 g F v (2 * g) * coeffTerminationBy_2 g F v (j - 2 * g) -
      ∑ l : Fin j, (F (2 * g) * F (j - 2 * g)).coeff (-((l : ℕ) : ℤ)) * coeffTerminationBy_2 g F v l
termination_by j
decreasing_by all_goals omega

private def toFunMapOne_5 {B : Type} [CommRing B] (ρ : A →+* B) : A⸨X⸩ →+* B⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : A →ₙ+* B)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem coeffIdentity_401 {B : Type} [CommRing B] (ρ : A →+* B) (y z : A⸨X⸩) (n : ℤ) :
    (y.map ρ * z.map ρ).coeff n = ρ ((y * z).coeff n) := by
  change (toFunMapOne_5 ρ y * toFunMapOne_5 ρ z).coeff n = _
  rw [← map_mul]
  exact HahnSeries.map_coeff _ _ _

private theorem coeffEqZero_60 {y z : A⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ijImpl hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge ijImpl.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem reduceIteEq_3 {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (h : j < 4 * g + 2 ∨ g = 0) :
    coeffTerminationBy_2 g F v j = v j := by
  rw [coeffTerminationBy_2.eq_1 g F v j]
  simp only [h, ↓reduceIte]

private theorem inlEq {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hj : j < 4 * g + 2) :
    coeffTerminationBy_2 g F v j = v j :=
  reduceIteEq_3 F v (Or.inl hj)

private theorem rangeIdentity_249 {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hg : 0 < g) (hj : 4 * g + 2 ≤ j) :
    coeffTerminationBy_2 g F v j = coeffTerminationBy_2 g F v (2 * g) * coeffTerminationBy_2 g F v (j - 2 * g) -
      ∑ l ∈ Finset.range j, (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * coeffTerminationBy_2 g F v l := by
  have h : ¬(j < 4 * g + 2 ∨ g = 0) := by omega
  rw [coeffTerminationBy_2.eq_1 g F v j]
  simp only [h, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun l => (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * coeffTerminationBy_2 g F v l) j]

private theorem strongInductionOnRangeIdentityGt {B : Type} [CommRing B] (ρ : A →+* B) (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) :
    ρ (coeffTerminationBy_2 g F v j) = coeffTerminationBy_2 g (fun i => (F i).map ρ) (ρ ∘ v) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j < 4 * g + 2 ∨ g = 0
    · rw [reduceIteEq_3 _ _ h, reduceIteEq_3 _ _ h]
      rfl
    · have hg : 0 < g := by omega
      have hj : 4 * g + 2 ≤ j := by omega
      rw [rangeIdentity_249 _ _        hg hj, rangeIdentity_249 _ _ hg hj, map_sub, map_mul, map_sum,
        ih _ (by omega), ih _ (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_mul, ih _ (Finset.mem_range.mp hl), coeffIdentity_401]

private theorem valueEqRange {g : ℕ} (C : MvPolynomialPolynomialConstBallData A g) (hE : C.ValuationSubringMvPolynomial) {a b : ℕ} (ha : a ≤ 4 * g + 1)
    (hb : b ≤ 4 * g + 1) (p : ℕ → A) : MarkedCurves.valueImpl p (C.f a * C.f b) =
      ∑ l ∈ Finset.range (8 * g + 3), (C.f a * C.f b).coeff (-(l : ℤ)) * p l := by
  have hlowImpl : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [MvPolynomialPolynomialConstBallData.c] using this
  have hprodImpl := coeffEqZero_60 (hlowImpl a) (hlowImpl b)
  unfold MarkedCurves.valueImpl
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f a * C.f b).coeff (-(l : ℤ)) * p l = 0
  rw [hprodImpl _ (by omega), zero_mul]

private theorem isPointIffValue (hgateInProof : CharZeroIntermediateFieldCondition_2) {g : ℕ} (hg : 0 < g) (C : MvPolynomialPolynomialConstBallData A g) (hC : C.IsAdmissibleImpl)
    (v : Fin (4 * g + 2) → A) :
    (∃ p, MarkedCurves.IsPointInProof C p ∧ ∀ j, p j.1 = v j) ↔
      (coeffTerminationBy_2 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) 0 = 1 ∧
        (∀ j ∈ C.cardLeDistBound, coeffTerminationBy_2 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) j = 0) ∧
        ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
          coeffTerminationBy_2 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) a *
            coeffTerminationBy_2 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) b =
          MarkedCurves.valueImpl (coeffTerminationBy_2 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0)) (C.f a * C.f b)) := by
  set w : ℕ → A := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with hw
  set q := coeffTerminationBy_2 g C.f w with hq
  constructor
  · rintro ⟨p, hp, hpvImpl⟩
    obtain ⟨h0, hMatrixBound, hrec, hmul⟩ := ((hgateInProof A g C p hg hC).1).mp hp
    have hpq : ∀ j, p j = q j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj : j < 4 * g + 2
        · rw [hq, inlEq _ _ hj, hw]
          simp only [hj, ↓reduceDIte]
          exact hpvImpl ⟨j, hj⟩
        · rw [hrec j (by omega), hq, rangeIdentity_249 _ _ hg (by omega), ← hq, ih _ (by omega), ih _ (by omega)]
          congr 1
          exact Finset.sum_congr rfl fun l hl => by rw [ih _ (Finset.mem_range.mp hl)]
    have hpq' : p = q := funext hpq
    subst hpq'
    exact ⟨h0, hMatrixBound, fun a ha b hb => hmul a ha b hb⟩
  · rintro ⟨h0, hMatrixBound, hmul⟩
    refine ⟨q, ((hgateInProof A g C q hg hC).1).mpr ⟨h0, hMatrixBound, fun j hj => ?_, hmul⟩, fun j => ?_⟩
    · rw [hq, rangeIdentity_249 _ _ hg (by omega)]
    · rw [hq, inlEq _ _ j.2, hw]
      simp [j.2]


private theorem rangeBound_81 (ν : RingSeminorm A) (f : ℕ → A) (K : ℕ) :
    ν (∑ l ∈ Finset.range K, f l) ≤ ∑ l ∈ Finset.range K, ν (f l) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem rangeLePow_27 (ν : RingSeminorm A) {x y : A} (c p : ℕ → A) {K s T : ℕ} (hsTImpl : s ≤ T)
    (hx : ν x ≤ 2 ^ T) (hy : ν y ≤ 2 ^ T) (hc : ∀ l < K, ν (c l) ≤ 2 ^ s) (hp : ∀ l < K, ν (p l) ≤ 2 ^ T) :
    ν (x * y - ∑ l ∈ Finset.range K, c l * p l) ≤ 2 ^ (2 * T + K) := by
  have hPowEqLeTrans_3 : (2 : ℝ) ^ T * 2 ^ T = 2 ^ (2 * T) := by rw [← pow_add]; ring_nf
  have h1 : ν (x * y) ≤ 2 ^ (2 * T) :=
    (map_mul_le_mul ν x y).trans (hPowEqLeTrans_3 ▸ mul_le_mul hx hy (apply_nonneg _ _) (by positivity))
  have h2 : ∑ l ∈ Finset.range K, ν (c l * p l) ≤ ∑ _l ∈ Finset.range K, (2 : ℝ) ^ (2 * T) := by
    refine Finset.sum_le_sum fun l hl => (map_mul_le_mul ν _ _).trans ?_
    have hl' := Finset.mem_range.1 hl
    calc ν (c l) * ν (p l) ≤ 2 ^ s * 2 ^ T := mul_le_mul (hc l hl') (hp l hl') (apply_nonneg _ _) (by positivity)
      _ = 2 ^ (s + T) := by rw [pow_add]
      _ ≤ 2 ^ (2 * T) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hK : ((K + 1 : ℕ) : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at hK
  calc ν (x * y - ∑ l ∈ Finset.range K, c l * p l)
      ≤ ν (x * y) + ν (∑ l ∈ Finset.range K, c l * p l) := map_sub_le_add ν _ _
    _ ≤ 2 ^ (2 * T) + K * 2 ^ (2 * T) := add_le_add h1 ((rangeBound_81 ν _ K).trans h2)
    _ = (K + 1) * 2 ^ (2 * T) := by ring
    _ ≤ 2 ^ K * 2 ^ (2 * T) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 2 ^ (2 * T + K) := by rw [← pow_add, add_comm]

private theorem powBoundInProof_980 {g s : ℕ} (hg : 0 < g) (ν : RingSeminorm A) (F : ℕ → A⸨X⸩) (v : ℕ → A)
    (hvImpl : ∀ j < 4 * g + 2, ν (v j) ≤ 2)
    (hc : ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ s) :
    ∀ n ≤ 8 * g + 2, ∀ j ≤ n, ν (coeffTerminationBy_2 g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
  have hbase : ∀ n j, j < 4 * g + 2 → ν (coeffTerminationBy_2 g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
    intro n j hj
    rw [inlEq F v hj]
    refine (hvImpl j hj).trans ?_
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((s + 2) * 4 ^ n) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 (by positivity))
  intro n
  induction n with
  | zero =>
    intro _ j hj
    exact hbase 0 j (by omega)
  | succ n ih =>
    intro hn j hj
    have ih' := ih (by omega)
    have hmono : (s + 2) * 4 ^ n ≤ (s + 2) * 4 ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases Nat.lt_or_ge n j with hjn | hjn
    · have hj1 : j = n + 1 := by omega
      subst hj1
      rcases Nat.lt_or_ge (n + 1) (4 * g + 2) with hlt | hle
      · exact hbase _ _ hlt
      rw [rangeIdentity_249 F v hg hle]
      have hA : s ≤ (s + 2) * 4 ^ n := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
      refine (rangeLePow_27 ν           _ _ hA (ih' _ (by omega)) (ih' _ (by omega))
        (fun l _ => hc (n + 1) hn l) (fun l hl => ih' l (by omega))).trans
        (pow_le_pow_right₀ (by norm_num) ?_)
      have h4 : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
      rw [pow_succ]
      nlinarith
    · exact (ih' j hjn).trans (pow_le_pow_right₀ (by norm_num) hmono)

end Sequence

private theorem logBound_6 {g : ℕ} (hg : 0 < g) :
    2 * ((ex (ex (ex^[20 * (9 * g + 3)] g)) + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ ex (arithmeticGenus g) + 1 := by
  have hsq := powBoundInProof_333 g
  have h1 := addBound_78 (ex^[20 * (9 * g + 3)] g)
  have h2 := addBound_78 (ex (ex^[20 * (9 * g + 3)] g))
  unfold arithmeticGenus
  generalize ex^[20 * (9 * g + 3)] g = s0 at hsq h1 h2 ⊢
  generalize ex (ex s0) = x at h2 ⊢
  have hx : 16 * g + 8 ≤ x := by nlinarith
  have h4 : 4 ^ (8 * g + 2) ≤ 2 ^ x := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : x < 2 ^ x := Nat.lt_two_pow_self
  have hA : 2 * ((x + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ (x + 2) * 2 ^ (x + 2) := by
    have e : 2 ^ (x + 2) = 2 ^ x * 4 := by rw [pow_add]; norm_num
    rw [e]
    have h5 : (x + 2) * 4 ^ (8 * g + 2) ≤ (x + 2) * 2 ^ x := Nat.mul_le_mul_left _ h4
    have h6Impl : x + 2 ≤ (x + 2) * 2 ^ x := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have hB : (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) ^ (8 * x + 2) :=
    calc (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) * (8 * x + 2) ^ (x + 2) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (8 * x + 2) ^ (x + 3) := by ring
      _ ≤ (8 * x + 2) ^ (8 * x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold ex
  omega

private theorem finsuppLeCard {g : ℕ} (hg : 0 < g) : 1 + (4 * g + 2) + (4 * g + 2) * (4 * g + 2) ≤ powLeAck_2 g := by
  have h := powBoundInProof_368 hg
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * arithmeticGenus g + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

private theorem mvPolynomialIdentity_7 {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (x : σ → S)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem hsurjMvPolynomial_2 : ArithmeticGeneratorsCondition_18 := by
  intro hE hgateInProof g N S co hg hS hinj hcoImpl
  classical
  obtain ⟨R, _, t, C, ht, hCV, hCS, hsurj, hHsurj_2, hbdImpl⟩ := hE.aevalEqAlgebraMap g N S co hg hS hcoImpl
  set γ : Option (Fin N ⊕ Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    fun o => o.elim (MvPolynomial.C t) (Sum.elim (fun p => MvPolynomial.C (C.imLmEqReLm co p)) X) with hγ
  have hMvPolynomialEqBy_5 : Function.Surjective (aeval γ : MvPolynomial _ ℤ → MvPolynomial (Fin (4 * g + 2)) R) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨Q, hQ⟩ := hsurj r
      refine ⟨rename (Option.map Sum.inl) Q, ?_⟩
      have hc : γ ∘ Option.map Sum.inl = (MvPolynomial.C ∘ fun o : Option (Fin N) => o.elim t (C.imLmEqReLm co)) := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, ← hQ, mvPolynomialIdentity_7 MvPolynomial.C, hc]
      rfl
    | add P Q hP hQ =>
      obtain ⟨a, rfl⟩ := hP
      obtain ⟨b, rfl⟩ := hQ
      exact ⟨a + b, map_add _ _ _⟩
    | mul_X P j hP =>
      obtain ⟨a, rfl⟩ := hP
      exact ⟨a * X (some (Sum.inr j)), by simp [γ]⟩
  obtain ⟨ν, onePoint_30, hHliftNorm, hlift⟩ := hE.norm.1 _ _ γ hMvPolynomialEqBy_5
  have hF := hbdImpl _ MvPolynomial.C ν onePoint_30 (hHliftNorm none) (fun p => hHliftNorm (some (Sum.inl p)))
  set F : ℕ → (MvPolynomial (Fin (4 * g + 2)) R)⸨X⸩ := fun j => (C.map MvPolynomial.C).f j with hArgIdentity
  obtain ⟨-, hy, -, -, -⟩ := hE.valuationLePow _ ν onePoint_30
  set s0 := ex^[20 * (9 * g + 3)] g with hs0
  have rEqZero : ∀ j ≤ 8 * g + 2, Bd ν s0 (F j) := fun j hj =>
    (hy _ _ (hF j)).1 _ (monotoneGtPow_4 g (by omega))
  have hpc : ∀ i ≤ 8 * g + 2, ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F i * F j).coeff (-(l : ℤ))) ≤ 2 ^ ex (ex s0) :=
    fun i hi j hj l => (hy _ _ ((hy _ _ ((hy _ _ (rEqZero i hi)).2.2.2.2.1 _ (rEqZero j hj))).1 _
      (addBound_78 s0))).2.2.2.2.2 _ (by omega)
  set v₀ : ℕ → MvPolynomial (Fin (4 * g + 2)) R := fun j => if h : j < 4 * g + 2 then X ⟨j, h⟩ else 0 with hv₀
  set p := coeffTerminationBy_2 g F v₀ with hp
  have hvImpl : ∀ j < 4 * g + 2, ν (v₀ j) ≤ 2 := fun j hj => by
    rw [show v₀ j = γ (some (Sum.inr ⟨j, hj⟩)) by simp [v₀, hj, γ]]
    exact hHliftNorm _
  set T := (ex (ex s0) + 2) * 4 ^ (8 * g + 2) with hT
  have hpT : ∀ j ≤ 8 * g + 2, ν (p j) ≤ 2 ^ T :=
    powBoundInProof_980 hg ν F v₀ hvImpl (fun j hj l => hpc _ (by omega) _ (by omega) l) _ le_rfl
  have hsTImpl : ex (ex s0) ≤ T := by
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have hexpImpl := logBound_6 hg
  rw [← hs0] at hexpImpl
  set σ := ex (arithmeticGenus g) + 1 with hσ
  have hNormEqNormMul_2 : (2 : ℝ) ^ (2 * T + (8 * g + 3)) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) hexpImpl
  have hHomogeneousEqConst : (2 : ℝ) ^ T + 2 ^ T ≤ 2 ^ σ := by
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set eqn : Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    Sum.elim (fun _ => p 0 - 1) (Sum.elim (fun j => if (j : ℕ) ∈ S then p j else 0)
      fun differentiableOnIdentity => p differentiableOnIdentity.1 * p differentiableOnIdentity.2 - ∑ l ∈ Finset.range (8 * g + 3), (F differentiableOnIdentity.1 * F differentiableOnIdentity.2).coeff (-(l : ℤ)) * p l) with hConeMemRange
  have hbound : ∀ e, ν (eqn e) ≤ 2 ^ σ := by
    rintro (_ | j | ⟨a, b⟩)
    · refine (map_sub_le_add ν _ _).trans ?_
      have h1 : ν 1 ≤ 2 ^ T := onePoint_30.trans (one_le_pow₀ (by norm_num))
      exact (add_le_add (hpT 0 (by omega)) h1).trans hHomogeneousEqConst
    · simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact (hpT _ (by omega)).trans ((le_add_of_nonneg_right (by positivity)).trans hHomogeneousEqConst)
      · rw [map_zero]; positivity
    · simp only [eqn, Sum.elim_inr]
      exact (rangeLePow_27 ν _ _ hsTImpl (hpT _ (by omega)) (hpT _ (by omega))
        (fun l hl => hpc _ (by omega) _ (by omega) l) (fun l hl => hpT _ (by omega))).trans hNormEqNormMul_2
  have hQ : ∀ e, ∃ Q, Bounded (σ + 1) Q ∧ aeval γ Q = eqn e := fun e => hlift _ σ (hbound e)
  choose Q hQ using hQ
  have hP : ∀ e, ∃ P : MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ, Bounded (powLeAck_2 g) P ∧
      ∀ (L : Type) [CommRing L] (x : Fin N ⊕ Fin (4 * g + 2) → L) (t' : L), (small g : L) * t' = 1 →
        aeval x P = (small g : L) ^ (σ + 1) * aeval (fun o => o.elim t' x) (Q e) := by
    intro e
    obtain ⟨P, hP1, hP2⟩ := hE.norm.2 _ (small g) _ (Q e) (hQ e).1
    refine ⟨P, ⟨hP1.1.trans ?_, hP1.2.trans (Nat.pow_le_pow_right two_pos ?_)⟩, fun L _ x t' ht' => hP2 L x t' ht'⟩
    all_goals exact smallBound_3 hg
  choose P hPb hPe using hP
  have hcard : Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2))) ≤ powLeAck_2 g := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := finsuppLeCard hg
    omega
  set eq := Fintype.equivFin (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
  refine ⟨fun k => if h : k.1 < Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
    then P (eq.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hPb _
    · exact ⟨by simp, by simp⟩
  intro L _ _ D v hD
  obtain ⟨hDV, hDE, hDN, hDS⟩ := hD
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨ρ, rfl⟩ := hHsurj_2 L D hs hDV hDN hDS
  set ρ' : MvPolynomial (Fin (4 * g + 2)) R →+* L := MvPolynomial.eval₂Hom ρ v with hLamBound_4
  have hMaximalIdealEqIdeal : ρ t = (small g : L)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    simpa using congrArg ρ ht
  have hElimIdentity_14 : ρ' ∘ γ = fun o => o.elim (small g : L)⁻¹ (Sum.elim ((C.map ρ).imLmEqReLm co) v) := by
    funext o
    rcases o with _ | p | j
    · simp [γ, ρ', hMaximalIdealEqIdeal]
    · simp [γ, ρ', MvPolynomialPolynomialConstBallData.imLmEqReLm, MvPolynomialPolynomialConstBallData.c, MvPolynomialPolynomialConstBallData.map, HahnSeries.map_coeff]
    · simp [γ, ρ']
  have hkeyImpl : ∀ e, aeval (Sum.elim ((C.map ρ).imLmEqReLm co) v) (P e) = 0 ↔ ρ' (eqn e) = 0 := by
    intro e
    rw [hPe e L _ _ (mul_inv_cancel₀ hs), ← hElimIdentity_14, ← mvPolynomialIdentity_7]
    erw [(hQ e).2]
    rw [mul_eq_zero]
    simp [hs]
  set matrixInProof_152 : ℕ → L := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with algebraMapInProof_161
  have hSubmoduleLeM : (fun i => (F i).map ρ') = (C.map ρ).f := by
    funext i
    ext n
    simp [F, ρ', MvPolynomialPolynomialConstBallData.map, HahnSeries.map_coeff]
  have shiftInProof_7 : ρ' ∘ v₀ = matrixInProof_152 := by
    funext j
    by_cases h : j < 4 * g + 2 <;> simp [v₀, matrixInProof_152, h, ρ']
  have hpL : ∀ j, ρ' (p j) = coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 j := fun j => by
    rw [hp, strongInductionOnRangeIdentityGt, hSubmoduleLeM, shiftInProof_7]
  have hAlgebraMapLeT : ∀ a b (n : ℤ), ρ' ((F a * F b).coeff n) = ((C.map ρ).f a * (C.map ρ).f b).coeff n := by
    intro a b n
    rw [← coeffIdentity_401, ← congrFun hSubmoduleLeM a, ← congrFun hSubmoduleLeM b]
  have hallImpl : (∀ e, ρ' (eqn e) = 0) ↔ (coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 0 = 1 ∧
      (∀ j ∈ (C.map ρ).cardLeDistBound, coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 j = 0) ∧ ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
        coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 a * coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 b =
          MarkedCurves.valueImpl (coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152) ((C.map ρ).f a * (C.map ρ).f b)) := by
    have e1 : ρ' (eqn (Sum.inl ())) = coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 0 - 1 := by simp [eqn, hpL]
    have e2 : ∀ j : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inl j))) =
        if (j : ℕ) ∈ S then coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 j else 0 := fun j => by
      simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp [hpL]
    have e3Impl : ∀ a b : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inr (a, b)))) =
        coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 a * coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152 b -
          MarkedCurves.valueImpl (coeffTerminationBy_2 g (C.map ρ).f matrixInProof_152) ((C.map ρ).f a * (C.map ρ).f b) := fun a b => by
      rw [valueEqRange _ hDE (by omega) (by omega)]
      simp [eqn, hpL, hAlgebraMapLeT, map_sum]
    have hMatrixBound : (C.map ρ).cardLeDistBound = S := hDS
    constructor
    · intro h
      refine ⟨sub_eq_zero.mp (e1 ▸ h _), fun j hj => ?_, fun a ha b hb => ?_⟩
      · have hj' : j < 4 * g + 2 := by have := (hS.2 j (hMatrixBound ▸ hj)).2; omega
        have hjSImpl : j ∈ S := hMatrixBound ▸ hj
        have := e2 ⟨j, hj'⟩
        rw [h] at this
        simp only [hjSImpl, ↓reduceIte] at this
        exact this.symm
      · have := e3Impl ⟨a, by omega⟩ ⟨b, by omega⟩
        rw [h] at this
        exact sub_eq_zero.mp this.symm
    · rintro ⟨h0, hgp, hab⟩ (_ | j | ⟨a, b⟩)
      · rw [e1, h0, sub_self]
      · rw [e2]
        split_ifs with hj
        · exact hgp _ (hMatrixBound ▸ hj)
        · rfl
      · rw [e3Impl, hab _ (by omega) _ (by omega), sub_self]
  rw [← isPointIffValue hgateInProof hg _ hDV v] at hallImpl
  rw [← hallImpl]
  constructor
  · intro hk e
    have hi := (eq e).2
    have := hk ⟨_, hi.trans_le hcard⟩
    simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
    exact (hkeyImpl e).1 this
  · intro hk k
    dsimp only
    split_ifs with h
    · exact (hkeyImpl _).2 (hk _)
    · simp

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
