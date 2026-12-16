module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesEqProd

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open mvPolynomialMatrix
variable {A B : Type} (F : Flat) {R : ℝ}

def endInProof_10 (Y : kroneckerMapTraceEnd) : mvPolynomialMatrix Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, finsuppStrictBound := Y.finsuppStrictBound }

def comapSubmodule_3 (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) : mvPolynomialMatrix A := (e.mul (endInProof_10 Y)).comapSubmodule (·, ())

theorem comapSubmoduleEqInl (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) (z) :
    (comapSubmodule_3 e Y).supportLeUniv z = e.supportLeUniv (fun l => z (.inl l)) + Y.supportLeUniv fun v => z (.inr v) := by
  simp only [comapSubmodule_3, mvPolynomialMatrix.supportLeUniv, mvPolynomialMatrix.mul, mvPolynomialMatrix.comapSubmodule, endInProof_10, kroneckerMapTraceEnd.supportLeUniv]; erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem comapSubmoduleIdentity_42 (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) (c : ℝ) : (comapSubmodule_3 e Y).up c = comapSubmodule_3 (e.up c) Y := by
  simp only [comapSubmodule_3, mvPolynomialMatrix.up, mvPolynomialMatrix.mul, mvPolynomialMatrix.comapSubmodule]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem comapSubmoduleZXCondition (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) (f : mvPolynomialMatrix B) :
    ((comapSubmodule_3 e Y).mul f).ZXCondition (comapSubmodule_3 (e.mul f) Y) := by
  refine ZXCondition.locComapSubmodule
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [comapSubmodule_3, mvPolynomialMatrix.supportLeUniv, mvPolynomialMatrix.mul, mvPolynomialMatrix.comapSubmodule, endInProof_10, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem comapSubmoduleZXCondition_3 (f : mvPolynomialMatrix B) (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) :
    (f.mul (comapSubmodule_3 e Y)).ZXCondition (comapSubmodule_3 (f.mul e) Y) := by
  refine ZXCondition.locComapSubmodule
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [comapSubmodule_3, mvPolynomialMatrix.supportLeUniv, mvPolynomialMatrix.mul, mvPolynomialMatrix.comapSubmodule, endInProof_10, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem comapSubmoduleZXCondition_2 {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') (Y : kroneckerMapTraceEnd) : (comapSubmodule_3 e Y).ZXCondition (comapSubmodule_3 e' Y) :=
  (h.mul (ZXCondition.reflImpl _)).comapSubmodule _

theorem comapSubmoduleZXCondition_4 (s : ℝ) (t : mvPolynomialMatrix B) (Y : kroneckerMapTraceEnd) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s (comapSubmodule_3 t Y) u k).ZXCondition ((integralIdentityIdentity_2 s t u k).mul (Y.shift !₂[0, s])) := by
  refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun z => ?_)
    (fun z _ => le_of_eq ?_)
  · simp [integralIdentityIdentity_2, kroneckerMapTraceEnd.mul, kroneckerMapTraceEnd.shift, kroneckerMapTraceEnd.leftInvSourceEq, comapSubmodule_3, mvPolynomialMatrix.mul, mvPolynomialMatrix.comapSubmodule, endInProof_10, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [integralIdentityIdentity_2, kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.mul, kroneckerMapTraceEnd.shift, kroneckerMapTraceEnd.leftInvSourceEq, comapSubmodule_3, mvPolynomialMatrix.mul, mvPolynomialMatrix.comapSubmodule, endInProof_10]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r => by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem aevalIdentityIdentity_24 (ω : A) (z) : (subInProof_9 A).T ω z = aevalIdentity_3 (z () = ω) := rfl

theorem valueEqZero_542 (z) : (subInProof_9 A).supportLeUniv z = 0 := by simp [mvPolynomialMatrix.supportLeUniv, subInProof_9]

theorem aevalIdentityEqInr_2 (s : ℝ) (τ : mvPolynomialMatrix A) (z) : (integralIdentityIdentity_2 s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  simp only [integralIdentityIdentity_2, aevalIdentityIdentity_24, mul_assoc, aevalIdentityIdentity_7]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h => by
    rw [aevalIdentityEqZero_3 fun e => h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (aevalIdentityEqOne rfl)).trans (mul_one _))

theorem shiftGtAevalIdentity (s : ℝ) (τ : mvPolynomialMatrix A) :
    (τ.shift !₂[0, s]).Loc (comapSubmodule_3 (subInProof_9 A) (integralIdentityIdentity_2 s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (comapSubmodule_3 (subInProof_9 A) (integralIdentityIdentity_2 s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α))).X l :=
    fun ω p l => match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.locInProof_5 (P := fun _ => A × ∀ l, τ.X l) n (fun _ p => τ.T p.1 p.2) (fun ω x' => ?_)
    (K := fun x x' => aevalIdentity_3 (x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ())) ∧
      ∀ l, x' (Sum.inr (Sum.inl l)) = x l)) ?_ (fun ω x => ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (Sum.inl ()) = ω ∧
        p = (x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) := by
      refine fun p => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ => ?_⟩
      subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩
      exacts [h, rfl, rfl]
    rw [Fintype.sum_eq_single ((x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) :
      A × ∀ l, τ.X l) fun p hp => by rw [aevalIdentityEqZero_3 fun h => hp ((hn p).1 h).2, zero_mul]]
    simp only [hn]
    exact congrArg₂ (· * ·) (congrArg aevalIdentity_3 (propext (and_iff_left rfl))).symm
      (aevalIdentityEqInr_2 s τ fun v => x' (Sum.inr v))
  · refine aevalIdentityMemSubmonoid (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (X' := (comapSubmodule_3 (subInProof_9 A) (integralIdentityIdentity_2 s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α))).X)
      (fun j x x' => match j with
        | none => x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ()))
        | some l => x' (Sum.inr (Sum.inl l)) = x l)
      (fun j => ?_) (fun x x' => ?_)
    · rcases j with _ | l <;> intro x₁ x₂ x₁' x₂' h h'
      · simp only [h' (Sum.inl ()) rfl, h' (Sum.inr (Sum.inr ())) rfl]
      · simp only [h' (Sum.inr (Sum.inl l)) rfl, h l rfl]
    · simp [Option.forall]
  · erw [Fintype.sum_eq_single (ω, x) fun p hp => ?_]
    · show τ.T ω x = aevalIdentity_3 (ω = ω ∧ ∀ l, x l = x l) * τ.T ω x
      rw [aevalIdentityEqOne (show ω = ω ∧ ∀ l, x l = x l from ⟨rfl, fun _ => rfl⟩), one_mul]
    · exact mul_eq_zero_of_left (aevalIdentityEqZero_3 fun h => hp (Prod.ext h.1.symm (funext h.2))) _
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain ⟨rfl, h⟩ : ω = p1 ∧ ∀ l, p2 l = x l := aevalIdentityIffP.1 hK
    obtain rfl := funext h
    refine le_of_eq ?_
    rw [comapSubmoduleEqInl]
    simp only [kroneckerMapTraceEnd.supportLeUniv, integralIdentityIdentity_2, mvPolynomialMatrix.supportLeUniv, mvPolynomialMatrix.shift, subInProof_9]; erw [Fintype.sum_sum_type]
    simp [n]; rfl

theorem zXConditionShift (s s' : ℝ) (t u : mvPolynomialMatrix A) :
    (evalEqZero (s + s') t u).ZXCondition ((evalEqZero s (subInProof_9 A) u).mul ((evalEqZero s' t (subInProof_9 A)).shift !₂[0, s])) := by
  have hl : (integralIdentityIdentity_2 (s + s') t u fun β α => aevalIdentity_3 (β = α)) =
      integralIdentityIdentity_2 s (t.shift !₂[0, s']) u fun β α => aevalIdentity_3 (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp only [integralIdentityIdentity_2, mvPolynomialMatrix.shift, this, add_assoc]; rfl
  have h := (((shiftUncurry (shiftGtAevalIdentity s' t) (Loc.reflImpl u) fun β α => aevalIdentity_3 (β = α)).evalDistinct).trans
    (comapSubmoduleZXCondition_4 s (subInProof_9 A) _ u _)).up (-((s + s') * Real.log (Fintype.card A)))
  rw [← hl] at h
  rw [withLpIdentity, withLpIdentity, withLpIdentity]
  convert h using 1
  simp only [kroneckerMapTraceEnd.mul, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.shift, kroneckerMapTraceEnd.leftInvSourceEq]; congr 1; ring

theorem pderivEqAeval (τ : mvPolynomialMatrix A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : kroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zMod_7 F = τ.mvPolynomialInProof_4 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.ZXCondition (comapSubmodule_3 (subInProof_9 A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by ext i; fin_cases i <;> simp
  by_cases hT : (integralIdentityIdentity_2 0 τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α)).T = 0
  · have hMulBound_29 : ∀ ω x, τ.T ω x = 0 := fun ω x => by
      simpa [aevalIdentityEqInr_2] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(kroneckerMapTraceEnd.mvPolynomialIdentity Unit τ.d).up (τ.mvPolynomialInProof_4 F), ?_, ?_, hτ,
      Loc.evalDistinct ?_ fun l => .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ => (); simp [kroneckerMapTraceEnd.mvPolynomialIdentity, kroneckerMapTraceEnd.up] at this
      exact one_ne_zero this
    · rw [kroneckerMapTraceEnd.zModIdentity_21, kroneckerMapTraceEnd.zModEqVleft]; simp
    · exact ⟨_, submonoidMembership 0, fun ω x => by simp [hMulBound_29], fun _ _ _ _ h => absurd rfl h⟩
  · refine ⟨_, hT, by simp [mvPolynomialMatrix.mvPolynomialInProof_4, withLpIdentity, kroneckerMapTraceEnd.zModIdentity_21], ?_, ?_⟩
    · rintro (l | ⟨⟩)
      · simpa [integralIdentityIdentity_2, h0] using hτ l
      · show ‖(0 : EuclideanPlane)‖ ≤ R; simpa using hR
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [mvPolynomialMatrix.shift, h0]
      exact (hs ▸ shiftGtAevalIdentity 0 τ).evalDistinct fun  l =>
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
