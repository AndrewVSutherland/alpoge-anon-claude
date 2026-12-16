module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules2
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import P.Framework.DyadicCycleBound.SumProductFormulas.SubmoduleGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
set_option maxRecDepth 8000
variable {l a n cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin a) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F)
abbrev CoeffConstantZeroCondition (cardFactorial l a n : ℕ) := Fin cardFactorial ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def toExtInProof_2 (cardFactorial_24 : Fin cardFactorial → F) (sh : Fin a × Fin l → F) (u : Fin a → submoduleInProof_6 l) : submoduleInProof_3 :=
  ∏ k, if cardFactorial_24 = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def ElimZeroCondition {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma elimIdentity_26 {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0)
    (t : J → Option A)
    (v : J → V) : ElimZeroCondition (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  have e1 : ∀ j : Option J, j.elim 0 (fun j => c (t j)) = c (j.bind t) := by
    rintro (_ | j) <;> simp [hc]
  constructor
  · intro h
    refine ⟨fun i => if hi : ∃ j, t j = some i then v hi.choose else 0,
      fun i hi => dif_neg fun ⟨j, hj⟩ => hi j hj, fun j => ?_⟩
    cases htjImpl : t j with
    | none => simpa using h (some j) none (by simp [htjImpl, hc])
    | some i =>
      have hi : ∃ j, t j = some i := ⟨j, htjImpl⟩
      simp only [Option.elim_some, dif_pos hi]
      exact h (some j) (some hi.choose) (by simp [htjImpl, hi.choose_spec])
  · rintro ⟨w, -, hw⟩ j j' h
    have e2 : ∀ j : Option J, j.elim 0 v = (j.bind t).elim 0 w := by
      rintro (_ | j) <;> simp [hw]
    simp only [e1, c.injective.eq_iff] at h
    rw [e2, e2, h]

variable {matrixSubmoduleZMod_3 subInProof_46 : Type} [Fintype matrixSubmoduleZMod_3] [Fintype subInProof_46]
def subringInProof_10 (morSubalgebraEndGt : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → F) (totalDegreeIffEval : subInProof_46 → Fin n → F) (w : subInProof_46 → submoduleInProof_6 l) : submoduleInProof_3 :=
  ∑ u : matrixSubmoduleZMod_3 × Fin a → submoduleInProof_6 l, adjoinEqTop (ElimZeroCondition (Sum.elim (fun j k => morSubalgebraEndGt j.1 (.inr (.inr (j.2, k)))) totalDegreeIffEval)
      (Sum.elim u w)) *
    ∏ j, toExtInProof_2 e cd (fun k => morSubalgebraEndGt j (.inl k)) (fun k => morSubalgebraEndGt j (.inr (.inl k))) fun r => u (j, r)

private lemma submoduleGtToExt_2 [Val] {ι : Type} {s : ℕ} (h : ∀ k, submoduleBinaryPolynomial s (𝓜.base k)) (cardFactorial_24 : Fin cardFactorial → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → zMod l → ι) :
    submoduleInProof_14 (card 𝓜.intermediateFieldInProof_6 + (card 𝓜.intermediateFieldInProof_6 * (5 * cardFactorial + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.intermediateFieldInProof_6 * (10 * s)))))
    fun x =>
      toExtInProof_2 e cd (fun k => x (cardFactorial_24 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have hCardIdentity_88 := submoduleInProof_4.submoduleCard_2 fun k => submoduleGt_33 cardFactorial_24 (cd k)
  have args := submoduleInProof_4.productSubmodules fun r => submoduleGtAdd_2 (ι := ι ⊕ 𝓜.intermediateFieldInProof_6)
    (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := submoduleGtProd fun k => actOutMatrix _ _ _
    (fun z : (ι ⊕ 𝓜.intermediateFieldInProof_6) ⊕ Fin a × zMod l → F => z (.inl (.inr k))) (CompCondition.existsArithmeticAbelianHeights _)
    (submoduleGt_5 (h k) fun residueEqZero : 𝓜.NumberFieldFinrankCondition_4 k × zMod l => .inr (e k residueEqZero.1, residueEqZero.2))
  refine (hCardIdentity_88.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [toExtInProof_2]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : (fun i => x (cardFactorial_24 i)) = cd k <;> simp [hk]

private lemma submoduleGtToExt [Val] {ι : Type} {s q : ℕ} (h : ∀ k, submoduleBinaryPolynomial s (𝓜.base k)) (cardFactorial_24 : Fin cardFactorial → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → zMod l → ι) (h2 : card 𝓜.intermediateFieldInProof_6 + cardFactorial ≤ q) (h3 : a + 999 ≤ q)
    (h3Impl : 1000 ≤ q) (h4 : l ≤ q) (h6Impl : 2 ^ l ≤ s) : submoduleInProof_14 (s * q ^ 25) fun x =>
      toExtInProof_2 e cd (fun k => x (cardFactorial_24 k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  refine submoduleInProof_27 (submoduleGtToExt_2 e cd h cardFactorial_24 sh u) ?_
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow h6Impl
  have hK : card 𝓜.intermediateFieldInProof_6 ≤ s * q ^ 1 := by nlinarith
  have hkbImpl : 5 * cardFactorial + 1 ≤ q ^ 2 := by nlinarith
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  generalize 2 ^ l = t at *
  refine aLePow_10 (addLePow_33 hK (addLePow_33 (mulLePow_27 hK hkbImpl) (addLePow_33 (mulLePow_8 (aLePow_7 h6Impl) (aLePow_6 (by omega)))
    (addLePow_33 (mulLePow_8 (mulLePow_27 (mulLePow_27 (mulLePow_8 (addLePow_33 (aLePow_7 h6Impl) (aLePow_7 h6Impl)) (aLePow_6 h3Impl)) hl) (powBoundInProof_497 2 hl)) (aLePow_6 (by omega)))
      (mulLePow_8 (mulLePow_8 (aLePow_7 le_rfl) (aLePow_6 (by omega))) (aLePow_6 (by omega))))))) (by omega)

private lemma submoduleGtSubring [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, submoduleBinaryPolynomial s (𝓜.base k))
    (morSubalgebraEndGt : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → ι) (totalDegreeIffEval : subInProof_46 → Fin n → ι) (w : subInProof_46 → zMod l → ι) (hi : card matrixSubmoduleZMod_3 ≤ N)
    (ho : card subInProof_46 ≤ N) (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2)
    (h2 : card 𝓜.intermediateFieldInProof_6 + cardFactorial ≤ q) (h3 : a + 999 ≤ q) (h3Impl : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l)
    (h6Impl : 2 ^ l ≤ s) : submoduleInProof_14 (N * (s * q ^ 50)) fun x =>
      subringInProof_10 e cd (fun j k => x (morSubalgebraEndGt j k)) (fun j k => x (totalDegreeIffEval j k)) fun j k => x (w j k) := by
  have cons := consMvPolynomial (ι ⊕ (matrixSubmoduleZMod_3 × Fin a) × zMod l) (Option (matrixSubmoduleZMod_3 × Fin a ⊕ subInProof_46)) (Fin n) (zMod l) σ
    (fun y j => j.elim 0 (Sum.elim (fun mvPolynomialInProof_22 k => y (.inl (morSubalgebraEndGt mvPolynomialInProof_22.1 (.inr (.inr (mvPolynomialInProof_22.2, k))))))
      fun o k => y (.inl (totalDegreeIffEval o k))))
    (fun y j => j.elim 0 (Sum.elim (fun mvPolynomialInProof_22 p => y (.inr (mvPolynomialInProof_22, p))) fun o p => y (.inl (w o p))))
    (by simp; nlinarith [Nat.mul_le_mul_right a hi])
    (by rintro (_ | (_ | _)) k <;> first | exact CompCondition.const 0 | exact CompCondition.existsArithmeticAbelianHeights _)
    (by rintro (_ | (_ | _)) p <;> first | exact CompCondition.const 0 | exact CompCondition.existsArithmeticAbelianHeights _)
  have ops := submoduleGtProd fun j : matrixSubmoduleZMod_3 => submoduleGtToExt e cd (ι := ι ⊕ (matrixSubmoduleZMod_3 × Fin a) × zMod l) h
    (fun k => .inl (morSubalgebraEndGt j (.inl k))) (fun k => .inl (morSubalgebraEndGt j (.inr (.inl k))))
    (fun r p => .inr ((j, r), p)) h2 h3 h3Impl h4 h6Impl
  refine (submoduleCard (submoduleInProof_14.mul cons ops)).mono ?_ fun x => by
    rw [subringInProof_10, ← sumIdentity_10 (A := matrixSubmoduleZMod_3 × Fin a) (B := zMod l)]; rfl
  have e1 : card matrixSubmoduleZMod_3 * a + card subInProof_46 + 1 ≤ N * (a + 2) := by nlinarith [Nat.mul_le_mul_right a hi]
  haveI : Fact (2 ≤ q) := ⟨by omega⟩
  have hs1 : 1 ≤ s := le_trans Nat.one_le_two_pow h6Impl
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  calc _ ≤ N * a * 2 ^ l + (1000 * (N * (a + 2)) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 +
        N * (s * q ^ 25)) := by gcongr
    _ = N * (a * 2 ^ l + 1000 * (a + 2) * (n + 2 ^ l + 1) * (σ + 1) ^ 2 + s * q ^ 25) := by ring
    _ ≤ N * (s * q ^ 50) := Nat.mul_le_mul_left _ (by
      generalize 2 ^ l = t at *
      exact aLePow_10 (addLePow_33 (addLePow_33 (mulLePow_8 (aLePow_7 h6Impl) (aLePow_6 (by omega))) (mulLePow_27 (mulLePow_8 (addLePow_33 (addLePow_33 (aLePow_7 (by omega))
        (aLePow_7 h6Impl)) (aLePow_7 hs1)) (castMatrix_2 (aLePow_6 h3Impl) (aLePow_6 (by omega)))) (powBoundInProof_497 2 hσ')))
        (mulLePow_27 (aLePow_7 le_rfl) le_rfl)) (by omega))

private lemma toExtIdentity_3 (hc : cd.Injective) (cardFactorial_24 sh u) :
    toExtInProof_2 e cd cardFactorial_24 sh u = 1 ∨ ∃ k x, toExtInProof_2 e cd cardFactorial_24 sh u = 𝓜.base k x := by
  unfold toExtInProof_2
  by_cases h : ∃ k, cardFactorial_24 = cd k
  · obtain ⟨k, hk⟩ := h
    exact .inr ⟨k, _, (Fintype.prod_eq_single k fun k' hk' =>
      if_neg fun h' => hk' (hc (h'.symm.trans hk))).trans (if_pos hk)⟩
  · exact .inl (prod_eq_one fun k _ => if_neg fun h' => h ⟨k, h'⟩)

private lemma subringInProof_290 {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, CoeffSupportCondition lo hi (𝓜.base k x))
    (morSubalgebraEndGt : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → F)
    (totalDegreeIffEval : subInProof_46 → Fin n → F) (w : subInProof_46 → submoduleInProof_6 l) : CoeffSupportCondition lo hi (subringInProof_10 e cd morSubalgebraEndGt totalDegreeIffEval w) := by
  have hs : ∀ cardFactorial_24 sh u, CoeffSupportCondition lo hi (toExtInProof_2 e cd cardFactorial_24 sh u) := fun cardFactorial_24 sh u => by
    rcases toExtIdentity_3 e cd hc cardFactorial_24 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [SignTypeExactsCondition.ackMembership.epImpl, h k x]
  unfold subringInProof_10
  exact CoeffSupportCondition.mprInProof fun u _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun j _ => hs _ _ _)

private lemma subringLeCard_2 {D finsuppAntidiagIffDegree : ℕ} (hc : cd.Injective) (h : ∀ k x, idealEqLog D (𝓜.base k x) ≤ 2 ^ finsuppAntidiagIffDegree)
    (morSubalgebraEndGt : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → F) (totalDegreeIffEval : subInProof_46 → Fin n → F) (w : subInProof_46 → submoduleInProof_6 l) :
    idealEqLog D (subringInProof_10 e cd morSubalgebraEndGt totalDegreeIffEval w) ≤ 2 ^ (card matrixSubmoduleZMod_3 * (a * 2 ^ l + finsuppAntidiagIffDegree)) := by
  have hs : ∀ cardFactorial_24 sh u, idealEqLog D (toExtInProof_2 e cd cardFactorial_24 sh u) ≤ 2 ^ finsuppAntidiagIffDegree := fun cardFactorial_24 sh u => by
    rcases toExtIdentity_3 e cd hc cardFactorial_24 sh u with h' | ⟨k, x, h'⟩ <;> rw [h']
    exacts [by rw [oneIdentity_84]; exact one_le_pow₀ one_le_two, h k x]
  unfold subringInProof_10
  refine (sumBound_2 _ _).trans
    ((sum_le_card_nsmul _ _ (2 ^ (card matrixSubmoduleZMod_3 * finsuppAntidiagIffDegree)) fun u _ => ?_).trans ?_)
  · refine mulLeCard.trans ((mul_le_of_le_one_left (valueNonneg _ _) (oneBound_3 _)).trans ?_)
    refine (prodBound _ _).trans
      ((prod_le_prod₀ (fun j _ => valueNonneg _ _) fun j _ => hs _ _ _).trans ?_)
    rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · rw [card_univ, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    ring

private lemma oneIdentity_118 (h0 : ∀ k, cd k ≠ 0) :
    subringInProof_10 e cd (0 : matrixSubmoduleZMod_3 → CoeffConstantZeroCondition cardFactorial l a n → F) (0 : subInProof_46 → Fin n → F) 0 = 1 := by
  rw [subringInProof_10, Fintype.sum_eq_single 0 fun u hu => by
    rw [valueEqZero_9, zero_mul]; exact fun h => hu (funext fun j => h (some (.inl j)) none rfl),
    oneIdentity_2, one_mul]
  · exact prod_eq_one fun j _ => prod_eq_one fun k _ => if_neg fun h => h0 k h.symm
  · intro j j' _
    rcases j with _ | (_ | _) <;> rcases j' with _ | (_ | _) <;> rfl

variable (J M γ : ℕ)
abbrev lstCardFactorial_2 := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev lstCardFactorial := Σ p : lstCardFactorial_2 J M, Fin (2 ^ p.1.1 * 1)
abbrev Lst (cardFactorial l a : ℕ) := lstCardFactorial_2 J M × Bool × Fin (2 ^ J * γ + 1) × CoeffConstantZeroCondition cardFactorial l a J
end
noncomputable section
variable {l a cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F)
  (J M γ : ℕ)
def submoduleInProof_138 (x : Lst J M γ cardFactorial l (a + 1) ⊕ lstCardFactorial J M × zMod l → F) : submoduleInProof_3 :=
  ∏ p : lstCardFactorial_2 J M, subringInProof_10 e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sumEqPow_9 (h : J ≤ M) (t : ℕ) : ∑ p : lstCardFactorial_2 J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  rw [Fintype.sum_sigma]
  have hj : ∀ j : Fin (J + 1), 2 ^ (M - j) * (2 ^ (j : ℕ) * t) = 2 ^ M * t := fun j => by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := j.2; omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hj]
  ring
lemma cardEqPow_7 (h : J ≤ M) : card (lstCardFactorial J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sumEqPow_9 h 1, mul_one]
lemma cardLeCardFactorial (h : J ≤ M) :
    card (Lst J M γ cardFactorial l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (cardFactorial + a * (l + J)) := by
  have hP : card (lstCardFactorial_2 J M) ≤ (J + 1) * 2 ^ M :=
    (Fintype.card_le_of_injective (fun p => (⟨p, ⟨0, by positivity⟩⟩ : lstCardFactorial J M))
      fun p p' e => congrArg Sigma.fst e).trans (cardEqPow_7 h).le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum]
  exact (Nat.mul_le_mul_right _ hP).trans (le_of_eq (by ring))
lemma submoduleEqOne_2 (h0 : ∀ k, cd k ≠ 0) : submoduleInProof_138 e cd J M γ 0 = 1 := by
  unfold submoduleInProof_138
  exact prod_eq_one fun p _ => oneIdentity_118 e cd h0
theorem submoduleInProof_271 [Val] {s q : ℕ} (h : ∀ k, submoduleBinaryPolynomial s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ)
    (h1 : 2 ^ J * γ ≤ 2 ^ l) (h2 : card 𝓜.intermediateFieldInProof_6 + cardFactorial ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q)
    (h5 : J ≤ l) (h6Impl : 2 ^ l ≤ s) :
    submoduleInProof_14 ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (submoduleInProof_138 e cd J M γ) := by
  refine (submoduleInProof_14.prodMemCard fun p : lstCardFactorial_2 J M => submoduleGtSubring e cd (N := 2 ^ p.1.1 * γ) (σ := l + q) h _ _ _ (by simp)
    (by simp only [Fintype.card_fin, mul_one]; exact Nat.le_mul_of_pos_right _ hγ)
    (Nat.mul_pos (Nat.two_pow_pos _) hγ) ?_ (by nlinarith) h2 (by omega) (by omega) h4
    (h5.trans Nat.lt_two_pow_self.le) h6Impl).mono ?_ fun x => rfl
  · have hp : 2 ^ p.1.1 * γ ≤ 2 ^ l :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 p.1.2))).trans h1
    rw [pow_add]
    exact Nat.mul_le_mul hp (by have := Nat.lt_two_pow_self (n := q); omega)
  · apply le_of_eq
    simp only [mul_assoc]
    rw [sumEqPow_9 hM]
    ring
theorem submoduleBound_21 {D finsuppAntidiagIffDegree lo hi : ℕ} (hc : cd.Injective)
    (h : ∀ k x, idealEqLog D (𝓜.base k x) ≤ 2 ^ finsuppAntidiagIffDegree ∧ CoeffSupportCondition lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) :
    idealEqLog D (submoduleInProof_138 e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + finsuppAntidiagIffDegree)) ∧
      CoeffSupportCondition lo hi (submoduleInProof_138 e cd J M γ x) := by
  unfold submoduleInProof_138
  refine ⟨(prodBound _ _).trans ?_, CoeffSupportCondition.inlMemInr fun p _ => subringInProof_290 e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => valueNonneg _ _)
    fun p _ => subringLeCard_2 e cd hc (fun k x => (h k x).1) _ _ _).trans ?_
  rw [prod_pow_eq_pow_sum]
  apply le_of_eq
  congr 1
  simp only [Fintype.card_fin, mul_assoc]
  rw [sumEqPow_9 hM]
  ring

end
end ArithmeticProofFramework.DyadicCycleBound
