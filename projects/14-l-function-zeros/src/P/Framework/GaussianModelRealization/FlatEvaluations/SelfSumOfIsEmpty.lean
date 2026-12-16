module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.RecLoc
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PropextHl

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def mvPolynomialMatrix.labGtRec (e : mvPolynomialMatrix A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (lab : ∀ p, A → M p)
    (q : Q → EuclideanPlane) : mvPolynomialMatrix A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  hFinitePlaceIdentity := Sum.rec e.hFinitePlaceIdentity inferInstance
  T ω z := if ∀ p, z (.inr p) = lab p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  finsuppStrictBound := e.finsuppStrictBound

def mvPolynomialMatrix.LabConvexHullCondition (e' e : mvPolynomialMatrix A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (lab : ∀ p, A → M p)
      (q : Q → EuclideanPlane),
    e'.ZXCondition (e.labGtRec M lab q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ
        (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab p ω

def mvPolynomialMatrix.ZXConditionCondition (R : ℝ) (e' e : mvPolynomialMatrix A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → EuclideanPlane), (∀ p, ‖q p‖ ≤ R) ∧ e'.ZXCondition (e.labGtRec (fun _ => Unit)
      (fun _ _ => ()) q)

namespace mvPolynomialMatrix
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem labEqAevalIdentity (e : mvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω z) :
    (e.labGtRec M lab q).T ω z = aevalIdentity_3 (∀ p, z (.inr p) = lab p ω) * e.T ω fun l => z (.inl l) :=
  aevalIdentityIdentity_5 _

private theorem labEqInl_2 (e : mvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (z) :
    (e.labGtRec M lab q).supportLeUniv z = e.supportLeUniv fun l => z (.inl l) := by
  show ∑ l : e.L ⊕ Q, _ + _ = _
  rw [Fintype.sum_sum_type]
  simp [supportLeUniv, mvPolynomialMatrix.labGtRec]

private def recGt (e : mvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.labGtRec M lab q).X l := Sum.rec y fun p => lab p ω

private theorem inlIdentity_6 (e : mvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω y) :
    (e.labGtRec M lab q).supportLeUniv (recGt e lab q ω y) = e.supportLeUniv y :=
  labEqInl_2 e lab q _

private theorem IndexMatrixCondition.labGtRec {P : A → Type} [∀ ω, Fintype (P ω)] {e : mvPolynomialMatrix A} {n c} (h : e.IndexMatrixCondition
    (P := P) n c)
    (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    (e.labGtRec M lab q).IndexMatrixCondition (fun ω y => recGt e lab q ω (n ω y)) c := by
  intro ω z
  refine (labEqAevalIdentity e lab q ω z).trans ((congrArg _ (h ω _)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← aevalIdentityIdentity_4]
  congr 1
  refine congrArg aevalIdentity_3 (propext ⟨fun ⟨h₁, h₂⟩ => funext fun l => ?_, ?_⟩)
  · rcases l with l | p'
    exacts [congrFun h₂ l, h₁ p']
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem lab_10 (e : mvPolynomialMatrix A) (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) : e.ZXCondition (e.labGtRec M lab q) :=
  ((IndexMatrixCondition.self e).detLog ((IndexMatrixCondition.self e).labGtRec lab q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun ω y => (inlIdentity_6 e lab q ω y).ge).evalDistinct fun l => .inr ⟨.inl l, rfl⟩

private theorem labLab {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)]
    (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B)
    (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) (lab' : ∀ p, B → M' p) (q' : Q' → EuclideanPlane) {N : Q ⊕ Q' → Type}
        {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → lab p ω.1 = lab p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → lab' p ω.2 = lab' p ω'.2) :
    ((e.labGtRec M lab q).mul (f.labGtRec M' lab' q')).ZXCondition ((e.mul f).labGtRec N lb (Sum.elim q q')) := by
  refine ((((IndexMatrixCondition.self e).labGtRec lab q).mul ((IndexMatrixCondition.self f).labGtRec lab' q')).detLog
    (((IndexMatrixCondition.self e).mul (IndexMatrixCondition.self f)).labGtRec lb _) ?_ fun ω y => le_of_eq ?_).evalDistinct ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' hd
    exacts [hd (.inl (.inl l)) rfl, h p ω ω' (hd (.inr (.inl p)) rfl), hd (.inl (.inr l)) rfl,
      h' p ω ω' (hd (.inr (.inr p)) rfl)]
  · simp only [addIdentity_195, inlIdentity_6]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem labGt_8 (a : ι → mvPolynomialMatrix A) {Q : ι → Type} [∀ i, Fintype (Q i)]
    {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (lab : ∀ i p, A → M i p) (q : ∀ i, Q i → EuclideanPlane) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ lab i p ω.2 = lab i p ω'.2) :
    (detEqFromCols fun i => (a i).labGtRec (M i) (lab i) (q i)).ZXCondition ((detEqFromCols a).labGtRec N lb fun p => q p.1 p.2) := by
  refine ((IndexMatrixCondition.detEqFromCols fun i => (IndexMatrixCondition.self (a i)).labGtRec (lab i) (q i)).detLog
    ((IndexMatrixCondition.detEqFromCols fun i => IndexMatrixCondition.self (a i)).labGtRec lb _) ?_ fun ω y => le_of_eq ?_).evalDistinct ?_
  · let T i := (a i).labGtRec (M i) (lab i) (q i)
    rintro (_ | ⟨j, l | p⟩) ⟨i, ω⟩ y ⟨i', ω'⟩ y' hd
    · exact hd (.inl none) rfl
    · have key i y ω : supIdentity T i (recGt (a i) (lab i) (q i) ω y) (some ⟨j, .inl l⟩) = supIdentity a i y (some
        ⟨j, l⟩) := by
        by_cases hj : j = i
        · subst hj
          exact (supIdentityIdentity_4 (a := T) _ (.inl l : (T j).L)).trans (supIdentityIdentity_4 _ l).symm
        · exact (supIdentityEqNone (a := T) _ hj (.inl l : (T j).L)).trans (supIdentityEqNone _ hj l).symm
      exact (key i y ω).trans ((hd (.inl (some ⟨j, l⟩)) rfl).trans (key i' y' ω').symm)
    · have he := hd (.inr ⟨j, p⟩) rfl
      by_cases hj : j = i
      · subst hj
        obtain ⟨rfl, h₂⟩ := h j p (j, ω) (i', ω') he rfl
        exact (supIdentityIdentity_4 (a := T) _ (.inr p : (T _).L)).trans ((congrArg some h₂).trans
          (supIdentityIdentity_4 (a := T) (recGt (a _) (lab _) (q _) _ y') (.inr p : (T _).L)).symm)
      · by_cases hj' : j = i'
        · exact absurd (h j p (i', ω') (i, ω) he.symm hj'.symm).1 (Ne.symm hj)
        · exact (supIdentityEqNone (a := T) _ hj (.inr p : (T j).L)).trans (supIdentityEqNone (a := T) _ hj' (.inr p :
            (T j).L)).symm
  · simp only [supIdentityIdentity_3, inlIdentity_6]
  · rintro (_ | ⟨j, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨j, l⟩), rfl⟩, .inr ⟨.inr ⟨j, p⟩, rfl⟩]

private theorem labIdentity_25 (e : mvPolynomialMatrix A) {N : Type} [Nonempty N] (lab : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = lab ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab ω := by
  choose! r hr using h
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end mvPolynomialMatrix

section
theorem mvPolynomialMatrix.ZXCondition.emptyElim {e e' : mvPolynomialMatrix A} (h : e'.ZXCondition e) : e'.LabConvexHullCondition e :=
  ⟨Empty, _, fun _ => Unit, _, fun _ _ => (), Empty.elim, h.trans (mvPolynomialMatrix.lab_10 e _ _), nofun⟩
theorem mvPolynomialMatrix.ZXCondition.emptyElim_4 {e e' : mvPolynomialMatrix A} (h : e'.ZXCondition e) (R : ℝ) : e'.ZXConditionCondition R e :=
  ⟨Empty, _, Empty.elim, nofun, h.trans (mvPolynomialMatrix.lab_10 e _ _)⟩
theorem mvPolynomialMatrix.LabConvexHullCondition.up {e e' : mvPolynomialMatrix A} (h : e'.LabConvexHullCondition e) (c : ℝ) : (e'.up c).LabConvexHullCondition (e.up c) :=
  let ⟨Q, _, M, _, lab, q, hi, hp⟩ := h
  ⟨Q, _, M, _, lab, q, hi.up le_rfl, hp⟩
theorem mvPolynomialMatrix.ZXConditionCondition.up {R : ℝ} {e e' : mvPolynomialMatrix A} (h : e'.ZXConditionCondition R e) (c : ℝ) : (e'.up c).ZXConditionCondition R
    (e.up c) :=
  let ⟨Q, _, q, hq, hi⟩ := h
  ⟨Q, _, q, hq, hi.up le_rfl⟩
theorem mvPolynomialMatrix.LabConvexHullCondition.mul {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e'.LabConvexHullCondition e) (h' : f'.LabConvexHullCondition f) :
    (e'.mul f').LabConvexHullCondition (e.mul f) := by
  obtain ⟨Q, _, M, _, lab, q, hi, hp⟩ := h
  obtain ⟨Q', _, M', _, lab', q', hi', hp'⟩ := h'
  let lb : ∀ p : Q ⊕ Q', A × B → Sum.elim (fun p => Option (M p)) (fun p => Option (M' p)) p :=
    fun p => match p with
    | .inl p => fun ω => some (lab p ω.1)
    | .inr p => fun ω => some (lab' p ω.2)
  refine ⟨Q ⊕ Q', _, _, fun p => by cases p <;> exact inferInstanceAs (Fintype (Option _)), lb,
    Sum.elim q q',
    (hi.mul hi').trans (mvPolynomialMatrix.labLab e f lab q lab' q' lb (fun _ _ _ h => Option.some.inj h)
      fun _ _ _ h => Option.some.inj h), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hq, hr⟩ := hp p
    refine ⟨Sum.inl '' S, fun l => match l with
        | .inl l => fun x => some (r l x)
        | .inr _ => fun _ => none,
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.1 _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hq, hr⟩ := hp' p
    refine ⟨Sum.inr '' S, fun l => match l with
        | .inl _ => fun _ => none
        | .inr l => fun x => some (r l x),
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.2 _ (right_ne_zero_of_mul hx) l hl)
theorem mvPolynomialMatrix.ZXConditionCondition.mul {R : ℝ} {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : e'.ZXConditionCondition R e)
    (h' : f'.ZXConditionCondition R f) :
    (e'.mul f').ZXConditionCondition R (e.mul f) := by
  obtain ⟨Q, _, q, hq, hi⟩ := h
  obtain ⟨Q', _, q', hq', hi'⟩ := h'
  exact ⟨Q ⊕ Q', _, Sum.elim q q', Sum.rec hq hq', (hi.mul hi').trans
    (mvPolynomialMatrix.labLab e f _ q _ q' (N := fun _ => Unit) (fun _ _ => ())
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem mvPolynomialMatrix.labLabGt {a a' : ι → mvPolynomialMatrix A} (h : ∀ i, (a' i).LabConvexHullCondition (a i)) : (detEqFromCols a').LabConvexHullCondition
    (detEqFromCols a) := by
  choose Q mvPolynomialEval_2 M ptsImage lab q hi hp using h
  let lb : ∀ p : Σ i, Q i, ι × A → Option (M p.1 p.2) :=
    fun p ω => if ω.1 = p.1 then some (lab p.1 p.2 ω.2) else none
  refine ⟨Σ i, Q i, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2,
    (mvPolynomialMatrix.relationReflTransGen hi).trans (mvPolynomialMatrix.labGt_8 a lab q lb fun i p ω ω' he hω => ?_), ?_⟩
  · by_cases h' : ω'.1 = i <;> simp_all [lb]
  rintro ⟨i, p⟩
  obtain ⟨S, r, hq, hr⟩ := hp i p
  obtain ⟨r', hr'⟩ := mvPolynomialMatrix.labIdentity_25 (detEqFromCols a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S) <| by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨fun o => o.map (r l), ?_⟩
    rintro ⟨j, ω⟩ x hx
    obtain ⟨y, rfl⟩ := mvPolynomialMatrix.strictMonoEqValuation hx
    by_cases hj : j = i
    · subst hj
      simp only [lb, ite_true, mvPolynomialMatrix.supIdentityIdentity_4]
      exact congrArg some (hr ω y (by rwa [mvPolynomialMatrix.supIdentityIdentity_10] at hx) l hl)
    · simp [lb, hj, mvPolynomialMatrix.supIdentityEqNone _ (Ne.symm hj)]
  exact ⟨_, r', by convert hq using 2; exact Set.image_image _ _ _, hr'⟩
end

private theorem valueEqZero_1185 [IsEmpty A] (s G : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u k).ex F G = 0 :=
  kroneckerMapTraceEnd.valueEqZero_84 F G (funext fun _ => by simp [integralIdentityIdentity_2])

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ)
include hG

private theorem labLeExp_2 {M Q : Type} [Fintype M] [Fintype Q] (lab : A → M) (q : Q → EuclideanPlane)
    {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l
        (x l) = lab ω) {δ : ℝ}
    (hδ : sinInProof (u.d '' S ∪ Set.range q) ≤ sinInProof (u.d '' S) + δ) :
    (integralIdentityIdentity_2 s t (u.labGtRec (fun _ => M) (fun _ => lab) q) k).ex F G ≤
      (integralIdentityIdentity_2 s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨dimInProof_29⟩⟩
  · rw [valueEqZero_1185]
    exact mul_nonneg (kroneckerMapTraceEnd.valueNonneg_16 F G _) (Real.exp_pos _).le
  set a := integralIdentityIdentity_2 s t u k
  let S' : Finset a.V := Finset.univ.filter fun v => ∃ l ∈ S, v = .inr l
  let c : ∀ v, a.X v → M := fun v => match v with
    | .inl _ => fun _ => lab dimInProof_29
    | .inr l => r l
  have hc : a.ExpMulCondition_2 S' c := fun x hx => by
    obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have key v (hvImpl : v ∈ S') : c v (x v) = lab α := by
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 hvImpl).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v hvImpl w hw => (key v hvImpl).trans (key w hw).symm
  have himgImpl : (integralIdentityIdentity_2 s t (u.labGtRec (fun _ => M) (fun _ => lab) q) k).ZXCondition (a.recGt (.inr l₀) (c
      (.inr l₀)) q) := by
    refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (fun v => match v with
        | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p))
      (by rintro ((l | l) | p) <;> rfl) (fun _ _ => 1)
      (fun v => match v with
        | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
      fun z _ => le_of_eq ?_
    · simp only [kroneckerMapTraceEnd.recGt, a, integralIdentityIdentity_2, mvPolynomialMatrix.labGtRec, id, Finset.prod_const_one, one_mul, aevalIdentityIdentity_5,
        Finset.mul_sum]
      have key (P P' : Prop) (b Y : ℚ) (h : Y ≠ 0 → (P ↔ P')) :
          b * (aevalIdentity_3 P * Y) = aevalIdentity_3 P' * (b * Y) := by
        by_cases hY : Y = 0
        · simp [hY]
        · rw [propext (h hY)]; ring
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => key _ _ _ _ fun hu =>
          ?_
      have := hr α _ hu l₀ h₀
      exact ⟨fun h p => (h p).trans this.symm, fun h p => (h p).trans this⟩
    · refine ((inlIdentity_5 s t _ k z).trans (congrArg _ (mvPolynomialMatrix.labEqInl_2 u _ q _))).trans ?_
      refine Eq.trans ?_ (kroneckerMapTraceEnd.inlIdentity_6 a (.inr l₀) (c (.inr l₀)) q _).symm
      exact Eq.symm (inlIdentity_5 s t u k _)
  have hrange : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext
    constructor
    · rintro ⟨⟨v, hvImpl⟩, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 hvImpl).2
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨.inr l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩⟩, rfl⟩
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F himgImpl hG).trans ((kroneckerMapTraceEnd.expBound_16 F a S' c hc
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  gcongr
  · exact kroneckerMapTraceEnd.valueNonneg_16 F G a
  rw [vleftEqRange, vleftEqRange, Set.Sum.elim_range, hrange]
  linarith

private theorem labReflLe {u' : mvPolynomialMatrix A} (h : u'.LabConvexHullCondition u) : (integralIdentityIdentity_2 s t u' k).ex F G ≤
    (integralIdentityIdentity_2 s t u k).ex F G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨dimInProof_29⟩⟩
  · rw [valueEqZero_1185]
    exact kroneckerMapTraceEnd.valueNonneg_16 F G _
  obtain ⟨Q, _, M, _, lab, q, hi, hp⟩ := h
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (zXCondition_4 (mvPolynomialMatrix.ZXCondition.reflImpl t) hi k) hG).trans ?_
  let logDiscr : Finset Q → ∀ p, A → M p := fun D => D.piecewise lab fun p _ => lab p dimInProof_29
  suffices ∀ D, (integralIdentityIdentity_2 s t (u.labGtRec M (logDiscr D) q) k).ex F G ≤ (integralIdentityIdentity_2 s t u k).ex F G by
    simpa [logDiscr] using this Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine kroneckerMapTraceEnd.ZXCondition.sumLeCard F (kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.evalDistinct (shiftUncurry (mvPolynomialMatrix.Loc.reflImpl t) ?_ k)) hG
    refine ((mvPolynomialMatrix.IndexMatrixCondition.self u).labGtRec _ q).detLog (mvPolynomialMatrix.IndexMatrixCondition.self u) (fun l ω y ω' y' hd => ?_)
      fun ω y => (mvPolynomialMatrix.inlIdentity_6 u _ q ω y).le
    rcases l with l | p
    · exact hd l rfl
    · show logDiscr ∅ p ω = logDiscr ∅ p ω'
      simp [logDiscr]
  | @insert p D hpD ih =>
    obtain ⟨S, r, hq, hr⟩ := hp p
    obtain ⟨l₀, h₀⟩ := (convexHull_nonempty_iff.1 ⟨_, hq⟩).of_image
    have : Nonempty (M p) := ⟨lab p dimInProof_29⟩
    obtain ⟨r', hr'⟩ := mvPolynomialMatrix.labIdentity_25 (u.labGtRec M (logDiscr D) q) (lab p) (Sum.inl '' S) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨r l, fun ω x hx => hr ω (fun l => x (.inl l))
        (fun h0 => hx ((mvPolynomialMatrix.labEqAevalIdentity u _ q ω x).trans (by rw [h0, mul_zero]))) l hl⟩
    have hK : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have hδ : sinInProof (u.d '' S ∪ Set.range fun _ : Unit => q p) ≤ sinInProof (u.d '' S) + 0 := by
      rw [add_zero, ← convexHullIdentity hK]
      exact eqEmptyOrNonemptyValueNonnegLe (Set.union_subset (subset_convexHull ℝ _) (Set.range_subset_iff.2 fun _ => hq))
        (isBounded_convexHull.2 hK)
    have step := labLeExp_2 (F := F) (s := s) hG t (u.labGtRec M (logDiscr D) q) k (lab p)
        (fun _ : Unit => q p) (S := Sum.inl '' S)
      ⟨l₀, h₀, rfl⟩ r' hr' (δ := 0) (by convert hδ using 4 <;> exact Set.image_image _ _ _)
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one] at step
    refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (kroneckerMapTraceEnd.MatrixTranslateIsSymmPhaseCases.evalDistinct (shiftUncurry (mvPolynomialMatrix.Loc.reflImpl t) ?_ k)) hG).trans (step.trans ih)
    refine ((mvPolynomialMatrix.IndexMatrixCondition.self u).labGtRec _ q).detLog (((mvPolynomialMatrix.IndexMatrixCondition.self u).labGtRec _ q).labGtRec _ _)
      (fun l ω y ω' y' hd => ?_) fun ω y => le_of_eq (by simp only [mvPolynomialMatrix.inlIdentity_6])
    rcases l with l | p'
    · exact hd (.inl (.inl l)) rfl
    · show logDiscr (insert p D) p' ω = logDiscr (insert p D) p' ω'
      by_cases hp' : p' = p
      · subst hp'
        have h₁ : lab p' ω = lab p' ω' := hd (.inr ()) rfl
        simpa [logDiscr] using h₁
      · have h₁ : logDiscr D p' ω = logDiscr D p' ω' := hd (.inl (.inr p')) rfl
        simpa [logDiscr, Finset.piecewise, hp'] using h₁

private theorem expBound_150 {R : ℝ} (hR : 0 ≤ R) {a a' : ι → mvPolynomialMatrix A} (h : ∀ i, (a' i).ZXConditionCondition R
    (a i))
    (k : B → ι × A → ℚ) : (integralIdentityIdentity_2 s t (mvPolynomialMatrix.detEqFromCols a') k).ex F G ≤
      (integralIdentityIdentity_2 s t (mvPolynomialMatrix.detEqFromCols a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [valueEqZero_1185]
    exact mul_nonneg (kroneckerMapTraceEnd.valueNonneg_16 F G _) (Real.exp_pos _).le
  choose Q mvPolynomialEval_2 q hq hi using h
  have himgImpl : (mvPolynomialMatrix.detEqFromCols a').ZXCondition
      ((mvPolynomialMatrix.detEqFromCols a).labGtRec (fun _ : (Σ i, Q i) => ι) (fun _ => Prod.fst) fun p => q p.1 p.2) :=
    (mvPolynomialMatrix.relationReflTransGen hi).trans (mvPolynomialMatrix.labGt_8 a (M := fun _ _ => Unit) (fun _ _ _ => ()) q
        (fun _ => Prod.fst)
      fun _ _ _ _ he hω => ⟨he.symm.trans hω, rfl⟩)
  refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (zXCondition_4 (mvPolynomialMatrix.ZXCondition.reflImpl t) himgImpl k) hG).trans ?_
  let r : ∀ o, (mvPolynomialMatrix.detEqFromCols a).X o → ι := fun o => match o with
    | none => id
    | some _ => fun _ => i₀
  refine labLeExp_2 hG t (mvPolynomialMatrix.detEqFromCols a) k Prod.fst _ (Set.mem_singleton none) r
    (fun ω x hx o ho => by
      rw [Set.mem_singleton_iff.1 ho]; exact not_not.1 fun hNeInProof => hx (mvPolynomialMatrix.valueEqZero_88 hNeInProof)) ?_
  have key : sinInProof ({0} ∪ Set.range fun p : (Σ i, Q i) => q p.1 p.2) ≤ sinInProof ({0} : Set EuclideanPlane) + 7 * R := by
    rw [valueEqZero_55, zero_add]
    refine (addBound_43 (K' := {(0 : EuclideanPlane)}) Bornology.isBounded_singleton hR
      fun p hp => ⟨0, rfl, ?_⟩).trans ?_
    · rcases hp with rfl | ⟨⟨i, p⟩, rfl⟩ <;> simp [hR, hq]
    · rw [valueEqZero_55, zero_add]
      nlinarith [Real.pi_le_four]
  convert key using 3 <;> exact Set.image_singleton
end link

theorem expIdentityMulLeMulOfNonnegLeftLe {s G : ℝ} (hG : 0 < G) {b b' : κ → mvPolynomialMatrix A} {a a' : ι → mvPolynomialMatrix A} (hb : ∀ k,
    (b' k).LabConvexHullCondition (b k))
    (ha : ∀ i, (a' i).LabConvexHullCondition (a i)) (m : Matrix κ ι ℚ) : (adjoinIdentity s b' a' m).ex F G ≤
        (adjoinIdentity s b a m).ex F G := by
  unfold adjoinIdentity
  rw [kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (labReflLe hG _ _ _ (mvPolynomialMatrix.labLabGt ha)).trans ?_
  rw [addZeroFinCasesGt F G s, addZeroFinCasesGt F G s (mvPolynomialMatrix.detEqFromCols b)]
  exact labReflLe hG _ _ _ (mvPolynomialMatrix.labLabGt hb)

theorem expBound_35 {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → mvPolynomialMatrix A} {a a' : ι → mvPolynomialMatrix A}
    (hb : ∀ k, (b' k).ZXConditionCondition R (b k)) (ha : ∀ i, (a' i).ZXConditionCondition R (a i)) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s b' a' m).ex F G ≤ (adjoinIdentity s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  unfold adjoinIdentity
  rw [kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add, add_div, Real.exp_add]
  refine (expBound_150 hG _ hR ha _).trans ?_
  rw [addZeroFinCasesGt F G s, addZeroFinCasesGt F G s (mvPolynomialMatrix.detEqFromCols b), mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (expBound_150 hG _ hR hb _) (Real.exp_pos _).le

variable {I : Finset BinaryIndex} {j : ℕ} {x : PartitionPath BinaryIndex} {E E' : Finset ℝ}

private def recLab (x : PartitionPath BinaryIndex) (E : Finset ℝ) (ω : UniformDyadicSample I j) : ∀ l, (cMFieldProperties_3 I j x E).X l :=
  Option.rec ω fun e => ω.lab (x e)

private theorem recLabGtOne (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    (cMFieldProperties_3 I j x E).IndexMatrixCondition (fun ω (_ : Unit) => recLab x E ω) fun _ _ => 1 := by
  intro ω z
  rw [Fintype.sum_unique, mul_one]
  refine (aevalIdentityIdentity_5 1).trans ((mul_one _).trans (congrArg aevalIdentity_3 (propext ⟨fun
      ⟨h₁, h₂⟩ => funext fun o => ?_, ?_⟩)))
  · rcases o with _ | e
    exacts [h₁, h₂ e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem sumConstZeroZeroAddEq (z) : (cMFieldProperties_3 I j x E).supportLeUniv z = -ioiLogUniv x I j := by
  simp [mvPolynomialMatrix.supportLeUniv, cMFieldProperties_3]

theorem detLogEvalDistinct (h : E ⊆ E') : (cMFieldProperties_3 I j x E).ZXCondition (cMFieldProperties_3 I j x E') := by
  refine ((recLabGtOne x E).detLog (recLabGtOne x E') ?_ fun _ _ => (sumConstZeroZeroAddEq _).trans_le
      (sumConstZeroZeroAddEq _).ge).evalDistinct ?_
  · rintro (_ | e) ω _ ω' _ hd
    exacts [hd none rfl, hd (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem topIdentity_63 (hx : x.IsFinitelySupportedFiltration) (hE : RenamingCondition_2 x E) {t : ℝ} (ht : 0 < t)
    (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hI⟩ := hx
  obtain ⟨T, hT⟩ := hI.high
  rcases le_total t T with h₁ | h₁
  · exact (hE.2 t T ht h₁ fun e he => .inl (h e he)).trans hT
  · exact top_le_iff.1 (hT ▸ hI.mono h₁)

theorem existsLabCMFieldProperties (hx : x.IsFinitelySupportedFiltration) (hE : RenamingCondition_2 x E) (hEImpl : ∀ e ∈ E', 0 < e) {R : ℝ}
    (hR : ∀ e ∈ E', e * derivMemW j ≤ R) :
    ∃ e, (cMFieldProperties_3 I j x E').ZXConditionCondition R e ∧ e.LabConvexHullCondition (cMFieldProperties_3 I j x E) := by
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let _ : Fintype Q := Fintype.ofFinite Q
  let pl : ℝ → EuclideanPlane := fun t => !₂[t * derivMemW j, 0]
  have hw : 0 ≤ derivMemW j := Real.sqrt_nonneg _
  refine ⟨(cMFieldProperties_3 I j x E).labGtRec (fun _ : Q => OnePointZModCondition I j) (fun t ω => ω.lab (x t.1)) fun t => pl t.1,
    ⟨E', inferInstance, fun t => pl t, fun t => ?_, ?_⟩, Q, inferInstance, _, inferInstance, _, _,
        mvPolynomialMatrix.ZXCondition.reflImpl _, ?_⟩
  · have ht := (hEImpl t t.2).le
    simpa [pl, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg hw] using hR t t.2
  · refine (((recLabGtOne x E').detLog (((recLabGtOne x E).labGtRec _ _).labGtRec _ _) ?_
      fun ω _ => le_of_eq (by simp only [mvPolynomialMatrix.inlIdentity_6, sumConstZeroZeroAddEq])).evalDistinct ?_)
    · rintro (_ | ⟨t, ht⟩) ω _ ω' _ hd
      · exact hd (.inl (.inl none)) rfl
      · by_cases hb : ∃ e ∈ E, t ≤ e
        · exact hd (.inl (.inr ⟨⟨t, ht⟩, hb⟩)) rfl
        · push Not at hb
          show ω.lab (x t) = ω'.lab (x t)
          rw [topIdentity_63 hx hE (hEImpl t ht) hb]
          funext i
          simp [UniformDyadicSample.lab, idealInclusion]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  · rintro ⟨⟨t, ht⟩, hb⟩
    have hNeInProof : (E.filter fun e => t ≤ e).Nonempty :=
      let ⟨e, he, hte⟩ := hb
      ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
    obtain ⟨he₀, hMemFilterMin'Mem⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hNeInProof)
    set e₀ := (E.filter fun e => t ≤ e).min' hNeInProof
    have ht0Impl : 0 < t := hEImpl t ht
    have hxe : x t = x e₀ := hE.2 t e₀ ht0Impl hMemFilterMin'Mem fun e he =>
      (lt_or_ge e t).imp_right fun hte => Finset.min'_le _ e (Finset.mem_filter.2 ⟨he, hte⟩)
    refine ⟨{none, some ⟨e₀, he₀⟩}, fun o => match o with
      | none => fun ω => ω.lab (x t)
      | some _ => id, ?_, ?_⟩
    · have hs := subset_convexHull ℝ ((cMFieldProperties_3 I j x E).d '' {none, some ⟨e₀, he₀⟩})
      convert (convex_convexHull ℝ _).smul_mem_of_zero_mem (hs ⟨none, Or.inl rfl, rfl⟩)
        (hs ⟨some ⟨e₀, he₀⟩, Or.inr rfl, rfl⟩)
        ⟨div_nonneg ht0Impl.le (ht0Impl.trans_le hMemFilterMin'Mem).le, div_le_one_of_le₀ hMemFilterMin'Mem
            (ht0Impl.trans_le hMemFilterMin'Mem).le⟩ using 1
      ext i
      fin_cases i <;> simp [pl, cMFieldProperties_3]
      rw [div_mul_eq_mul_div, eq_div_iff (ht0Impl.trans_le hMemFilterMin'Mem).ne']
      ring
    · rintro ω z hz o (rfl | rfl) <;> simp_all [cMFieldProperties_3]

end ArithmeticProofFramework.FlatRealization
