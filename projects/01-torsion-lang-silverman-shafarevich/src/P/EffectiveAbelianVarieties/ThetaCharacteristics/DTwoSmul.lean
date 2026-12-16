import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ConsValFourNeZero

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : ZmultiplesCarrier n → k} {a a' b b' : ZmultiplesCarrier n}
open ChartsAndUniformization.AddSubAssocZsmulOneTheory

theorem powDistinct_26 {G : Type} [AddCommGroup G] {z z' : G → k} {w : k}
    (H : ∀ a b c d γ, a + b + c + d = 2 • γ → z a * z b * z c * z d = w * (z' a * z' b * z' c * z' d))
    (s : ∀ β, ∃ γ, z (β + 2 • γ) ≠ 0) : ∃ (c : k) (χ : G → k), c ≠ 0 ∧ χ 0 = 1 ∧
      (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ x, χ x ^ 2 = 1) ∧ ∀ β, z β = c * χ β * z' β := by
  choose γ s using s
  have e := fun β => H _ _ _ _ (2 • (β + 2 • γ β)) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) +
    (β + 2 • γ β) = _ by module)
  have s' : ∀ β, z' (β + 2 • γ β) ≠ 0 := fun β o => by simpa [o, s β] using e β
  obtain ⟨ρ, r⟩ : ∃ ρ : G → k, ∀ β, z (β + 2 • γ β) = ρ β * z' (β + 2 • γ β) :=
    ⟨_, fun β => (div_mul_cancel₀ _ (s' β)).symm⟩
  have r₀ : ∀ β, ρ β ≠ 0 := fun β => left_ne_zero_of_mul (r β ▸ s β)
  have q : ∀ a b c d δ, a + b + c + d = 2 • δ → ρ a * ρ b * ρ c * ρ d = w := fun a b c d δ u => by
    have := H _ _ _ _ (δ + γ a + γ b + γ c + γ d) (show a + 2 • γ a + (b + 2 • γ b) + (c + 2 • γ c) +
      (d + 2 • γ d) = _ by linear_combination (norm := module) u)
    simp only [r] at this
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (s' a) (s' b)) (s' c)) (s' d)) ?_
    linear_combination this
  have o := r₀ 0
  refine ⟨ρ 0, fun x => ρ x / ρ 0, o, div_self o, fun x y => ?_, fun x => ?_, fun β => ?_⟩
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero (r₀ (x + y)) o) ?_
    linear_combination q (x + y) (x + y) 0 0 (x + y) (by module) - q x y (x + y) 0 (x + y) (by module)
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero o o) ?_
    linear_combination q x x 0 0 x (by module) - q 0 0 0 0 0 (by module)
  · have := H _ _ _ _ (2 • β + 3 • γ β) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) + β = _ by
      module)
    rw [r, ← q β β β β (2 • β) (by module)] at this
    rw [mul_div_cancel₀ _ o]
    refine mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero (r₀ β) (s' β))) ?_
    linear_combination this

theorem isIntegralIdentity_7 (x y : (n → ℤ) × (n → ℤ)) : isIntegralInProof (x + y) = isIntegralInProof x + isIntegralInProof y := by ext i <;> simp [isIntegralInProof]

theorem isIntegralMemSubmodule_2 (x : (n → ℤ) × (n → ℤ)) : isIntegralInProof x ∈ submoduleInProof_19 n := isIntegralIff_2.2 ⟨x, rfl⟩

theorem isIntegralIdentity_5 (l : (n → ℤ) × (n → ℤ)) (i : n) : subIsSymm (isIntegralInProof (Pi.single i 1, 0)) (isIntegralInProof l) = l.2 i ∧
    subIsSymm (isIntegralInProof (0, Pi.single i 1)) (isIntegralInProof l) = (-l.1 i : ℤ) := by
  simp [subIsSymm, isIntegralInProof, dotProduct, Pi.single_apply]

theorem isIntegralIdentity_6 (h : EvenSubmoduleCardZmultiplesData 2 E θ) {χ : (n → ℤ) × (n → ℤ) → k} (h₀ : χ 0 = 1)
    (h₁ : ∀ x y, χ (x + y) = χ x * χ y) (h₂ : ∀ x, χ x ^ 2 = 1) :
    ∃ l, ∀ x, χ x = E (subIsSymm (isIntegralInProof x) (isIntegralInProof l)) := by
  classical
  let l : (n → ℤ) × (n → ℤ) := (fun i => if χ (0, Pi.single i 1) = 1 then 0 else -1,
    fun i => if χ (Pi.single i 1, 0) = 1 then 0 else 1)
  have ad : ∀ x y, E (subIsSymm (isIntegralInProof (x + y)) (isIntegralInProof l)) = E (subIsSymm (isIntegralInProof x) (isIntegralInProof l)) * E (subIsSymm (isIntegralInProof y) (isIntegralInProof l)) :=
    fun x y => by rw [← h.add, isIntegralIdentity_7, smulSndEq, smulSndEq, smulSndEq, map_add, LinearMap.add_apply]
  have z : E (subIsSymm (isIntegralInProof 0) (isIntegralInProof l)) = 1 := by simp [subIsSymm, isIntegralInProof, dotProduct, aevalIffSumAlgEquiv h]
  let P : AddSubgroup ((n → ℤ) × (n → ℤ)) :=
    { carrier := {x | χ x = E (subIsSymm (isIntegralInProof x) (isIntegralInProof l))}
      zero_mem' := h₀.trans z.symm
      add_mem' := fun {x y} a b => (h₁ x y).trans (by rw [ad, ← a, ← b])
      neg_mem' := fun {x} a => mul_left_cancel₀ (algebraMapNeZero_2 h (subIsSymm (isIntegralInProof x) (isIntegralInProof l))) (by
        rw [← ad, ← a, ← h₁, add_neg_cancel, h₀, z]) }
  have u : ∀ x, χ x = E (if χ x = 1 then 0 else 1) := fun x => by
    split_ifs with c
    · rw [c, aevalIffSumAlgEquiv h]
    · rw [h.one, (sq_eq_one_iff.1 (h₂ x)).resolve_left c]
  refine ⟨l, fun x => show x ∈ P from ?_⟩
  rw [show x = ∑ i, x.1 i • (Pi.single i 1, 0) + ∑ i, x.2 i • (0, Pi.single i 1) by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  refine add_mem (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
    (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
  · rw [(isIntegralIdentity_5 l i).1]
    simp [l]
  · rw [(isIntegralIdentity_5 l i).2]
    split_ifs with c <;> simp [l, c]

theorem addIdentity_1101 (h : EvenSubmoduleCardZmultiplesData 2 E θ) (A β : ZmultiplesCarrier n) {l} (hl : l ∈ submoduleInProof_19 n) :
    T E θ A (β + l) = E (l.1 ⬝ᵥ l.2 + subIsSymm β l) * T E θ A β ∧
      T E θ (A + l) β = E (l.1 ⬝ᵥ l.2 + subIsSymm A l) * E (2 * subIsSymm β l) * T E θ A β := by
  rw [T, T, T, ← add_assoc, add_right_comm A l, h.mapsToIdentity _ l hl]
  simp only [← mul_assoc, ← h.add, smulSndEq, map_add, LinearMap.add_apply, dotProductCommEq_3 l A]
  constructor <;> congr 2 <;> ring

theorem mulIdentity_793 (h : ratFuncSubmodule E θ) (h' : ratFuncSubmodule E θ') : PrImpl E θ θ' a a' ↔ ∃ c, c ≠ 0 ∧
    ∀ β, 4 • β ∈ submoduleInProof_19 n → T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  refine exists_congr fun c => and_congr_right' ?_
  refine ⟨fun e β m => ?_, fun e => funext fun b => e _ (castNeZeroFieldSimpMem four_ne_zero b)⟩
  obtain ⟨z, hz⟩ := isIntegralIff_2.1 m
  obtain ⟨b, l, -⟩ := subIdentity_37 four_ne_zero hz
  rw [← add_sub_cancel (natDegreeEqEval b) β, (addIdentity_1101 h.matrixInProof_21 _ _ l).1, (addIdentity_1101 h'.matrixInProof_21 _ _ l).1, mul_left_comm]
  exact congrArg _ (congrFun e b)

theorem PrImpl.reflImpl : PrImpl E θ θ a a := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem PrImpl.symm (p : PrImpl E θ θ' a a') : PrImpl E θ' θ a' a :=
  let ⟨c, u, v⟩ := p
  ⟨(c⁻¹ : k), inv_ne_zero u, by rw [v, inv_smul_smul₀ u]⟩

theorem PrImpl.trans {dInProof} (p : PrImpl E θ θ' a a') (q : PrImpl E θ' dInProof a' b) : PrImpl E θ dInProof a b :=
  let ⟨c, u, v⟩ := p
  let ⟨d, x, y⟩ := q
  ⟨c * d, mul_ne_zero u x, by rw [v, y, smul_smul]⟩

theorem powMemSubmodule_25 {i j : ℕ} (h : 2 ^ i • a ∈ submoduleInProof_19 n) (l : i ≤ j) : 2 ^ j • a ∈ submoduleInProof_19 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem h _

theorem algebraMapIdentity_8.add (h : algebraMapIdentity_8 a) (h' : algebraMapIdentity_8 b) : algebraMapIdentity_8 (a + b) :=
  let ⟨i, u⟩ := h
  let ⟨j, v⟩ := h'
  ⟨i + j, by rw [smul_add]; exact add_mem (powMemSubmodule_25 u le_self_add) (powMemSubmodule_25 v le_add_self)⟩

theorem algebraMapIdentity_8.existsCharZeroIsAlgClosed (h : algebraMapIdentity_8 a) : algebraMapIdentity_8 (-a) := h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

theorem algebraMapIdentity_8.smul (h : algebraMapIdentity_8 a) (m : ℕ) : algebraMapIdentity_8 (m • a) :=
  h.imp fun _ u => by rw [smul_comm]; exact nsmul_mem u m

theorem isIntegralNeZero (h : ratFuncSubmodule E θ) (s : submoduleAddSubmonoid θ) (d : algebraMapIdentity_8 a) (x : (n → ℤ) × (n → ℤ)) :
    ∃ y, T E θ a ((4 : ℚ)⁻¹ • isIntegralInProof (x + 2 • y)) ≠ 0 := by
  obtain ⟨b, u, v⟩ := s (a + (4 : ℚ)⁻¹ • isIntegralInProof x) (d.add ⟨2, by
    convert isIntegralMemSubmodule_2 x using 1
    module⟩)
  obtain ⟨y, hy⟩ := isIntegralIff_2.1 u
  refine ⟨y, mul_ne_zero (algebraMapNeZero_2 h.matrixInProof_21 _) ?_⟩
  convert v using 2
  rw [two_smul, isIntegralIdentity_7, isIntegralIdentity_7, ← hy]
  module

theorem isIntegralMemSubmodule (x : (n → ℤ) × (n → ℤ)) : 4 • (4 : ℚ)⁻¹ • isIntegralInProof x ∈ submoduleInProof_19 n := by
  convert isIntegralMemSubmodule_2 x using 1
  module

theorem cNeIsIntegral_2 (h : EvenSubmoduleCardZmultiplesData 2 E θ) (A : ZmultiplesCarrier n) (l : (n → ℤ) × (n → ℤ)) : ∃ c, c ≠ 0 ∧ ∀ x,
    T E θ (A + 2 • isIntegralInProof l) ((4 : ℚ)⁻¹ • isIntegralInProof x) = c * E (subIsSymm (isIntegralInProof x) (isIntegralInProof l)) * T E θ A ((4 : ℚ)⁻¹ • isIntegralInProof x) := by
  refine ⟨_, algebraMapNeZero_2 h ((2 • isIntegralInProof l).1 ⬝ᵥ (2 • isIntegralInProof l).2 + subIsSymm A (2 • isIntegralInProof l)), fun x => (addIdentity_1101 h _ _ (nsmul_mem (isIntegralMemSubmodule_2 l) 2)).2.trans ?_⟩
  congr 3
  simp only [smulSndEq, map_smul, two_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem mulEqPow_69 (h : ratFuncSubmodule E θ) (h' : ratFuncSubmodule E θ') (t : (2 : k) ≠ 0) {c c₀ : k} {x y z w : ZmultiplesCarrier n}
    (p : ∀ b : toLexInProof n 4, T E θ (4 • (-(2 • a : ZmultiplesCarrier n))) (natDegreeEqEval b) = c * T E θ' (4 • (-(2 • a' : ZmultiplesCarrier n))) (natDegreeEqEval b))
    (o : ∀ b : toLexInProof n 4, T E θ 0 (natDegreeEqEval b) = c₀ * T E θ' 0 (natDegreeEqEval b)) (hx : 4 • x ∈ submoduleInProof_19 n) (hy : 4 • y ∈ submoduleInProof_19 n)
    (hz : 4 • z ∈ submoduleInProof_19 n) (hw : 4 • w ∈ submoduleInProof_19 n) (q : 2 • (x + y + z + -w) ∈ submoduleInProof_19 n) :
    T E θ (4 • a) x * T E θ (4 • a) y * T E θ (4 • a) z * T E θ (4 • a) w = c₀ ^ 3 * c *
      (T E θ' (4 • a') x * T E θ' (4 • a') y * T E θ' (4 • a') z * T E θ' (4 • a') w) := by
  obtain ⟨κ, ι, r⟩ := cardEqSum E ![x, y, z, -w] (fun j => by
    fin_cases j
    exacts [hx, hy, hz, show 4 • -w ∈ _ by rw [smul_neg]; exact neg_mem hw])
    (by rw [Fin.sum_univ_four]; exact q)
  have m : ∀ A : ZmultiplesCarrier n, ∑ j, ![A, A, A, -A] j = 2 • A := fun A => by
    rw [Fin.sum_univ_four]
    change A + A + A + -A = _
    module
  have g : ∀ A : ZmultiplesCarrier n, 4 • (-(2 • A : ZmultiplesCarrier n)) = -(4 • A : ZmultiplesCarrier n) - 4 • A := fun A => by module
  rw [g, g] at p
  generalize 4 • a = A at p ⊢
  generalize 4 • a' = A' at p ⊢
  have r₁ := r θ h _ _ (m A)
  have r₂ := r θ' h' _ _ (m A')
  simp only [Fin.prod_univ_four, cons_val, negAddEvenEq h.matrixInProof_21, negAddEvenEq h'.matrixInProof_21, sub_self, p, o] at r₁ r₂
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card n) t) ?_
  rw [r₁, mul_left_comm, r₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable (h : ratFuncSubmodule E θ) (h' : ratFuncSubmodule E θ') (t : (2 : k) ≠ 0) (s : submoduleAddSubmonoid θ) (s' : submoduleAddSubmonoid θ') (o : PrImpl E θ θ' 0 0)
include h t s

theorem PrImpl.inj (d : algebraMapIdentity_8 a) (p : PrImpl E θ θ a 0) : a ∈ submoduleInProof_19 n := by
  obtain ⟨j, hj⟩ := d
  induction j generalizing a with
  | zero => simpa using hj
  | succ j ih =>
  obtain ⟨l, hl⟩ := isIntegralIff_2.1 (ih (a := a + a) (by
    simpa using PrImpl.add h h t s s .reflImpl ⟨_, hj⟩ ⟨_, hj⟩ p p) (by rwa [← two_smul ℕ, smul_smul]))
  obtain ⟨c, -, p⟩ := (mulIdentity_793 h h).1 p
  obtain ⟨d, d₀, q⟩ := cNeIsIntegral_2 h.matrixInProof_21 0 l
  rw [show 4 • a = 0 + 2 • isIntegralInProof l by rw [← hl]; module, smul_zero] at p
  have ev : ∀ x, d * E (subIsSymm (isIntegralInProof x) (isIntegralInProof l)) = c := fun x => by
    obtain ⟨y, u⟩ := isIntegralNeZero h s (a := 0) ⟨0, by simp⟩ x
    rw [← mul_right_cancel₀ u ((q _).symm.trans (p _ (isIntegralMemSubmodule _))), show subIsSymm (isIntegralInProof (x + 2 • y)) (isIntegralInProof l) =
      subIsSymm (isIntegralInProof x) (isIntegralInProof l) + 2 * (y.1 ⬝ᵥ l.2 - y.2 ⬝ᵥ l.1 : ℤ) by
        simp [subIsSymm, isIntegralInProof, dotProduct, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
        ring, h.matrixInProof_21.add, mulEqOne_22 h.matrixInProof_21, mul_one]
  have one : ∀ x (z : ℤ), subIsSymm (isIntegralInProof x) (isIntegralInProof l) = z → 2 ∣ z := fun x z e => by_contra fun u => by
    have := mul_left_cancel₀ d₀ ((ev x).trans (ev 0).symm)
    obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
    rw [e, show subIsSymm (isIntegralInProof 0) (isIntegralInProof l) = 0 by simp [subIsSymm, isIntegralInProof, dotProduct], aevalIffSumAlgEquiv h.matrixInProof_21] at this
    push_cast at this
    rw [h.matrixInProof_21.add, mulEqOne_22 h.matrixInProof_21, h.matrixInProof_21.one] at this
    exact t (by linear_combination -this)
  choose u hu using fun i => one (0, Pi.single i (-1)) (l.1 i) (by
    simp [subIsSymm, isIntegralInProof, dotProduct, Pi.single_apply])
  choose v hvImpl using fun i => one (Pi.single i 1, 0) (l.2 i) (by
    simp [subIsSymm, isIntegralInProof, dotProduct, Pi.single_apply])
  refine isIntegralIff_2.2 ⟨(u, v), ?_⟩
  ext i
  · have := congrFun (congrArg Prod.fst hl) i
    simp [isIntegralInProof, hu] at this ⊢
    linarith
  · have := congrFun (congrArg Prod.snd hl) i
    simp [isIntegralInProof, hvImpl] at this ⊢
    linarith

include h' s' o

theorem PrImpl.mulMemOfReal (d : algebraMapIdentity_8 a) (p : PrImpl E θ θ' (2 • a) (2 • a')) :
    ∃ l, 2 • l ∈ submoduleInProof_19 n ∧ PrImpl E θ θ' a (a' + l) := by
  obtain ⟨c, -, p⟩ := p.existsCharZeroIsAlgClosed h h'
  obtain ⟨c₀, -, o⟩ := o
  obtain ⟨e, χ, e₀, χ₀, χ₁, χ₂, u⟩ := powDistinct_26 (w := c₀ ^ 3 * c)
    (z := fun x => T E θ (4 • a) ((4 : ℚ)⁻¹ • isIntegralInProof x)) (z' := fun x => T E θ' (4 • a') ((4 : ℚ)⁻¹ • isIntegralInProof x))
    (fun x y z w γ q => mulEqPow_69 h h' t (congrFun p) (fun b => by
      simpa only [subIffIdeal, T, smul_zero, Pi.smul_apply, smul_eq_mul] using congrFun o b) (isIntegralMemSubmodule x) (isIntegralMemSubmodule y) (isIntegralMemSubmodule z) (isIntegralMemSubmodule w) (by
      have := congrArg isIntegralInProof q
      rw [two_smul] at this
      simp only [isIntegralIdentity_7] at this
      convert sub_mem (isIntegralMemSubmodule_2 γ) (isIntegralMemSubmodule_2 w) using 1
      linear_combination (norm := module) (2 : ℚ)⁻¹ • this)) (isIntegralNeZero h s (d.smul 4))
  obtain ⟨l, hl⟩ := isIntegralIdentity_6 h.matrixInProof_21 χ₀ χ₁ χ₂
  obtain ⟨f, f₀, q⟩ := cNeIsIntegral_2 h'.matrixInProof_21 (4 • a') l
  refine ⟨(2 : ℚ)⁻¹ • isIntegralInProof l, by
    rw [show 2 • (2 : ℚ)⁻¹ • isIntegralInProof l = isIntegralInProof l by module]; exact isIntegralMemSubmodule_2 l, (mulIdentity_793 h h').2
    ⟨e / f, div_ne_zero e₀ f₀, fun β m => ?_⟩⟩
  obtain ⟨x, hx⟩ := isIntegralIff_2.1 m
  obtain rfl : β = (4 : ℚ)⁻¹ • isIntegralInProof x := by rw [← hx]; module
  rw [show 4 • (a' + (2 : ℚ)⁻¹ • isIntegralInProof l) = 4 • a' + 2 • isIntegralInProof l by module, q, ← hl]
  refine (u x).trans ?_
  field_simp

theorem powMemSubmodule_21 (j : ℕ) : ∀ a : ZmultiplesCarrier n, 2 ^ j • a ∈ submoduleInProof_19 n → ∃ a', 2 ^ j • a' ∈ submoduleInProof_19 n ∧ PrImpl E θ θ' a a' := by
  induction j with
  | zero => exact fun a m => ⟨0, by simp, o.mapsToIdentity h h' (by simpa using m) (by simp)⟩
  | succ j ih =>
    intro a m
    obtain ⟨b, u, v⟩ := ih (2 • a) (by rwa [smul_smul])
    obtain ⟨b, rfl⟩ : ∃ b', b = 2 • b' := ⟨(2 : ℚ)⁻¹ • b, by module⟩
    obtain ⟨l, x, y⟩ := PrImpl.mulMemOfReal h h' t s s' o ⟨_, m⟩ v
    refine ⟨_, ?_, y⟩
    rw [pow_succ, mul_smul, smul_add, smul_add]
    exact add_mem u (nsmul_mem x _)

theorem subMemSubmodule_12 (d : algebraMapIdentity_8 a) (d' : algebraMapIdentity_8 a') (d'' : algebraMapIdentity_8 b') (p : PrImpl E θ θ' a a') (q : PrImpl E θ θ' a b') :
    a' - b' ∈ submoduleInProof_19 n := by
  have := PrImpl.add h h' t s s' o d d.existsCharZeroIsAlgClosed p (q.existsCharZeroIsAlgClosed h h')
  rw [add_neg_cancel] at this
  rw [sub_eq_add_neg]
  exact (this.symm.trans o).inj h' t s' (d'.add d''.existsCharZeroIsAlgClosed)

theorem powMemSubmodule_17 (j : ℕ) : ∃ A : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : ZmultiplesCarrier n, 2 ^ j • a ∈ submoduleInProof_19 n →
    2 ^ j • mvPolynomialInProof_5 A a ∈ submoduleInProof_19 n ∧ PrImpl E θ θ' a (mvPolynomialInProof_5 A a) := by
  let Γ : AddSubgroup (ZmultiplesCarrier n × ZmultiplesCarrier n) :=
    { carrier := {x | 2 ^ j • x.1 ∈ submoduleInProof_19 n ∧ 2 ^ j • x.2 ∈ submoduleInProof_19 n ∧ PrImpl E θ θ' x.1 x.2}
      zero_mem' := ⟨by simp, by simp, o⟩
      add_mem' := fun u v => ⟨by simpa using add_mem u.1 v.1, by simpa using add_mem u.2.1 v.2.1,
        PrImpl.add h h' t s s' o ⟨_, u.1⟩ ⟨_, v.1⟩ u.2.2 v.2.2⟩
      neg_mem' := fun u => ⟨by simpa using u.1, by simpa using u.2.1, u.2.2.existsCharZeroIsAlgClosed h h'⟩ }
  let ε : n ⊕ n → (n → ℤ) × (n → ℤ) := Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)
  have natDegreeBound : ∀ {a : ZmultiplesCarrier n}, 2 ^ j • a ∈ submoduleInProof_19 n ↔ ∃ x, a = ((2 : ℚ) ^ j)⁻¹ • isIntegralInProof x := fun {a} =>
    isIntegralIff_2.trans (exists_congr fun x => by
      rw [eq_inv_smul_iff₀ (by positivity), ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, Nat.cast_ofNat])
  choose b b₁ b₂ using fun i => powMemSubmodule_21 h h' t s s' o j _ (natDegreeBound.2 ⟨ε i, rfl⟩)
  choose z hz using fun i => natDegreeBound.1 (b₁ i)
  refine ⟨of fun i i' => Sum.elim (z i').1 (z i').2 i, fun a m => ?_⟩
  obtain ⟨x, rfl⟩ := natDegreeBound.1 m
  have := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.zsmul_mem
    (x := (((2 : ℚ) ^ j)⁻¹ • isIntegralInProof (ε i), b i)) ⟨natDegreeBound.2 ⟨_, rfl⟩, b₁ i, b₂ i⟩ (Sum.elim x.1 x.2 i)
  refine And.right (show (_, _) ∈ Γ from ?_)
  convert this using 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, isIntegralInProof, ε, mvPolynomialInProof_5, hz, mulVec, dotProduct, Pi.single_apply,
    mul_comm, mul_left_comm, mul_assoc]

theorem normLePadicAlgCl (j : ℕ) : ∃ A B : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : ZmultiplesCarrier n, 2 ^ j • a ∈ submoduleInProof_19 n →
    mvPolynomialInProof_5 B (mvPolynomialInProof_5 A a) - a ∈ submoduleInProof_19 n ∧ ∀ a', algebraMapIdentity_8 a' → (PrImpl E θ θ' a a' ↔ a' - mvPolynomialInProof_5 A a ∈ submoduleInProof_19 n) := by
  obtain ⟨A, hA⟩ := powMemSubmodule_17 h h' t s s' o j
  obtain ⟨B, hB⟩ := powMemSubmodule_17 h' h t s' s o.symm j
  refine ⟨A, B, fun a m => ?_⟩
  obtain ⟨u, v⟩ := hA a m
  obtain ⟨x, y⟩ := hB _ u
  exact ⟨subMemSubmodule_12 h' h t s' s o.symm ⟨_, u⟩ ⟨_, x⟩ ⟨_, m⟩ y v.symm, fun a' d =>
    ⟨fun p => subMemSubmodule_12 h h' t s s' o ⟨_, m⟩ d ⟨_, u⟩ p v, fun l => v.mapsToIdentity h h' (by simp) l⟩⟩

end ThetaConstants.K

end
