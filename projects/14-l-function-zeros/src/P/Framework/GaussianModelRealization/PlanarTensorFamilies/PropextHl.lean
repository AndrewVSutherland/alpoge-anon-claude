module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialMatrixShift

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.mvPolynomialMatrix
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

def IndexMatrixCondition (e : mvPolynomialMatrix A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, aevalIdentity_3 (x = n ω p) * c ω p

theorem IndexMatrixCondition.self (e : mvPolynomialMatrix A) : e.IndexMatrixCondition (fun _ y => y) e.T :=
  fun ω x => (aevalIdentityIdentity_7 x (e.T ω)).symm

def algebraicIndependentAlgebraic (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem addIdentity_195 (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (x y) :
    (e.mul f).supportLeUniv (algebraicIndependentAlgebraic e f x y) = e.supportLeUniv x + f.supportLeUniv y :=
  inlIdentity_4 e f _

theorem IndexMatrixCondition.mul {e : mvPolynomialMatrix A} {f : mvPolynomialMatrix B} {n c n' c'} (h : e.IndexMatrixCondition (P := P) n c)
    (h' : f.IndexMatrixCondition (P := P') n' c') :
    (e.mul f).IndexMatrixCondition (P := fun ω => P ω.1 × P' ω.2)
      (fun ω p => algebraicIndependentAlgebraic e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h ω.1 _) (h' ω.2 _)).trans ?_
  beta_reduce
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← aevalIdentityIdentity_4]
  exact congrArg (· * _) (congrArg aevalIdentity_3 (propext ⟨fun H => funext (Sum.rec (congrFun H.1)
    (congrFun H.2)), fun H => H ▸ ⟨rfl, rfl⟩⟩))

theorem IndexMatrixCondition.detEqFromCols [Fintype ι] {a : ι → mvPolynomialMatrix A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).IndexMatrixCondition (P := P i) (n i) (c i)) :
    (detEqFromCols a).IndexMatrixCondition (P := fun ω => P ω.1 ω.2) (fun ω p => supIdentity a ω.1 (n ω.1 ω.2 p))
      fun ω => c ω.1 ω.2 := fun ω z =>
  (supIdentityIdentity_2 a ω z).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ =>
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (aevalIdentityIdentity_8 _ _)

theorem IndexMatrixCondition.detLog {e e' : mvPolynomialMatrix A} {m n c} (h : e.IndexMatrixCondition (P := P) m c) (h' : e'.IndexMatrixCondition n c)
    (hdetImpl : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.supportLeUniv (m ω p) ≤ e'.supportLeUniv (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key : ∀ x ω p, (∀ l, R l x (n ω p)) ↔ x = m ω p := fun x ω p =>
    ⟨fun H => funext fun l => let ⟨ω', p', hn, hx⟩ := H l; hx.trans (hdetImpl l ω p ω' p' hn).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  have hR : ∀ l, ProdCoeSortCondition e.d e'.d (e.d l) (R l) := fun l _ _ _ _ hx hx' => by
    simp +contextual only [R, hx l rfl, hx']
  exact Loc.locInProof_5 n c h' (aevalIdentityMemSubmonoid e.d R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [h ω x, key])
    fun ω x p _ hK => (key x ω p).1 (aevalIdentityIffP.1 hK) ▸ hw ω p

end ArithmeticProofFramework.FlatRealization.mvPolynomialMatrix
