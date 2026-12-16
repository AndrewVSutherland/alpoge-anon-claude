import P.ShafarevichVarieties.EffectiveDefinability.AndNot
import P.ShafarevichVarieties.EffectiveDefinability.UnpairPrimrec2
set_option autoImplicit false

namespace NatPairUnpairPairTheory.NatPairUnpairPairTheory_2
open Classical
noncomputable section
variable {σ : Type} {AnalyticOnNhdBallMapsToKroneckerData : σ → Type} [∀ s, Nonempty (AnalyticOnNhdBallMapsToKroneckerData s)]

def matrixEqAeval_2 {s : σ} (a : AnalyticOnNhdBallMapsToKroneckerData s) : ∀ s, AnalyticOnNhdBallMapsToKroneckerData s := Function.update (fun _ => Classical.ofNonempty) s a
theorem aIdentity_152 {s : σ} (a : AnalyticOnNhdBallMapsToKroneckerData s) : matrixEqAeval_2 a s = a := Function.update_self _ _ _
def dualInProof_2 {s : σ} (F : (ℕ → ∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → AnalyticOnNhdBallMapsToKroneckerData s) : IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) := (fun w => matrixEqAeval_2 (F w), fun _ _ => True)
omit [∀ s, Nonempty (AnalyticOnNhdBallMapsToKroneckerData s)] in
def dualInProof_5 {a b : σ} (r : AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → Prop) : IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) := (fun w => w 0, fun u v => r (u a) (v b))
theorem canonicalHeightsIdentity_14 {D : ℕ → IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s)} {c : ℕ} {s : σ} {F : (ℕ → ∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → AnalyticOnNhdBallMapsToKroneckerData s} (h : D c = dualInProof_2 F) (B) (e : ℕ) :
    val D B (matrixGtEval c e) s = F fun i => val D B (canonicalHeights_9 e i) := (congrFun (canonicalHeightsIdentity_9 h B e) s).trans (aIdentity_152 _)
def powLeDist_2 (M : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData) : ∀ Γ : List σ, (ℕ → ∀ s, M.T s) → padicAlgCl M Γ
  | [], _ => ()
  | s :: Γ, w => (w 0 s, powLeDist_2 M Γ fun i => w (i + 1))
def dualPair (c : IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → ℕ) (s : σ) : ℕ := c (dualInProof_5 fun x y : AnalyticOnNhdBallMapsToKroneckerData s => x = y)
def dualPair_2 {a b s : σ} (f : AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → AnalyticOnNhdBallMapsToKroneckerData s) : IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) := dualInProof_2 fun w => f (w 0 a) (w 1 b)
def pairDualPair (n x y : ℕ) : ℕ := matrixGtEval n (Nat.pair x (Nat.pair y 0))
theorem quotDualPairEq {D : ℕ → IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s)} {c : ℕ} {a b s : σ} {f : AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → AnalyticOnNhdBallMapsToKroneckerData s} (h : D c = dualPair_2 f) (B) (x y : ℕ) :
    val D B (pairDualPair c x y) s = f (val D B x a) (val D B y b) := (canonicalHeightsIdentity_14 h B _).trans (by simp)
def AlgebraicNumbersMatrixIntermediate (c : IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → ℕ) (t : ℕ → Prop) : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData where
  T s := Quot fun x y => t (pairTraceIdentity (dualPair c s) x y)
  ap f x y := Quot.mk _ (pairDualPair (c (dualPair_2 f)) x.out y.out)
  addBound_2 a := Quot.mk _ (matrixGtEval (c (dualInProof_2 fun _ => a)) 0)
  pderivGt r x y := t (pairTraceIdentity (c (dualInProof_5 r)) x.out y.out)
def mk (c : IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → ℕ) (t : ℕ → Prop) (x : ℕ) (s : σ) : (AlgebraicNumbersMatrixIntermediate c t).T s := Quot.mk _ x
def E1Impl (c : IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → ℕ) (t : ℕ → Prop) (Γ : List σ) (e : ℕ) : padicAlgCl (AlgebraicNumbersMatrixIntermediate c t) Γ := powLeDist_2 _ Γ fun i => mk c t (canonicalHeights_9 e i)
def subalgebraInProof_4 (D : ℕ → IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s)) (B : ∀ s, AnalyticOnNhdBallMapsToKroneckerData s) (Γ : List σ) (e : ℕ) : padicAlgCl (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) Γ :=
  powLeDist_2 (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) Γ fun i => val D B (canonicalHeights_9 e i)
theorem pairIdentity_18 (c : IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → ℕ) (t) (s Γ) (x e : ℕ) : E1Impl c t (s :: Γ) (Nat.pair x e) = (mk c t x s, E1Impl c t Γ e) := by
  show (mk c t (canonicalHeights_9 (Nat.pair x e) 0) s, E1Impl c t Γ (Nat.pair x e).unpair.2) = _
  rw [canonicalHeightsEqX, Nat.unpair_pair]
omit [∀ s, Nonempty (AnalyticOnNhdBallMapsToKroneckerData s)] in
theorem pairIdentity_14 (D : ℕ → IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s)) (B) (s Γ) (x e : ℕ) : subalgebraInProof_4 D B (s :: Γ) (Nat.pair x e) = (val D B x s, subalgebraInProof_4 D B Γ e) := by
  show (val D B (canonicalHeights_9 (Nat.pair x e) 0) s, subalgebraInProof_4 D B Γ (Nat.pair x e).unpair.2) = _
  rw [canonicalHeightsEqX, Nat.unpair_pair]

omit [∀ s, Nonempty (AnalyticOnNhdBallMapsToKroneckerData s)] in
theorem traceIdentityDualPair (s : σ) : SubringLamCondition (U := ∀ s, AnalyticOnNhdBallMapsToKroneckerData s) (fun _ _ => True) fun c D B => ∀ x y, traceIdentity_5 D B (pairTraceIdentity (dualPair c s) x y) ↔ val D B x s = val D B y s :=
  (SubringLamCondition.sym _).mono (fun _ _ h => h) fun _ _ B h => traceIdentityIff h B

theorem dualPairIdentity {a b s : σ} (f : AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → AnalyticOnNhdBallMapsToKroneckerData s) :
    SubringLamCondition (fun c t => ∀ x y, (AlgebraicNumbersMatrixIntermediate c t).ap f (mk c t x a) (mk c t y b) = mk c t (pairDualPair (c (dualPair_2 f)) x y) s)
      fun c D B => ∀ x y, val D B (pairDualPair (c (dualPair_2 f)) x y) s = f (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Primrec fun e => pairDualPair n (canonicalHeights_9 e i) (canonicalHeights_9 e j) := fun n i j => primrecGt_10 n (primrecGtPair_2 (primrecGtCanonicalHeights i) (primrecGtCanonicalHeights j))
  refine ((((SubringLamCondition.sym (dualPair_2 f)).depGt ((traceIdentityDualPair a).depGt ((traceIdentityDualPair b).depGt (traceIdentityDualPair s)))).axImpl
    (fun c => (ValuationCondition.pairTraceIdentity (dualPair c a) (primrecGtCanonicalHeights 0) (primrecGtCanonicalHeights 1)).instMaxInProof (ValuationCondition.pairTraceIdentity (dualPair c s) (p (c (dualPair_2 f)) 0 2) (p (c (dualPair_2 f)) 1 2)))
    fun c D B h e k => ?_).axImpl
    (fun c => (ValuationCondition.pairTraceIdentity (dualPair c b) (primrecGtCanonicalHeights 0) (primrecGtCanonicalHeights 1)).instMaxInProof (ValuationCondition.pairTraceIdentity (dualPair c s) (p (c (dualPair_2 f)) 2 0) (p (c (dualPair_2 f)) 2 1)))
    fun c D B h e k => ?_).mono (fun c t h x y => ?_) fun c D B h => quotDualPairEq h.1 B
  · exact (h.2.2.2 _ _).2 (by rw [quotDualPairEq h.1, quotDualPairEq h.1, (h.2.1 _ _).1 k])
  · exact (h.2.2.2 _ _).2 (by rw [quotDualPairEq h.1, quotDualPairEq h.1, (h.2.2.1 _ _).1 k])
  · have h1 := pairInProof_12 (A := fun x x' y => t (pairTraceIdentity (dualPair c a) x x') → t (pairTraceIdentity (dualPair c s) (pairDualPair (c (dualPair_2 f)) x y) (pairDualPair (c (dualPair_2 f)) x' y))) h.1.2
    have h2 := pairInProof_12 (A := fun y y' x => t (pairTraceIdentity (dualPair c b) y y') → t (pairTraceIdentity (dualPair c s) (pairDualPair (c (dualPair_2 f)) x y) (pairDualPair (c (dualPair_2 f)) x y'))) h.2
    exact (quotIdentity (fun x => mk c t (pairDualPair (c (dualPair_2 f)) x (Quot.out (mk c t y b))) s) (fun x x' k => Quot.sound (h1 x x' _ k)) x).trans
      (quotIdentity (fun y => mk c t (pairDualPair (c (dualPair_2 f)) x y) s) (fun y y' k => Quot.sound (h2 y y' x k)) y)

theorem pderivGtIff {a b : σ} (r : AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → Prop) :
    SubringLamCondition (fun c t => ∀ x y, (AlgebraicNumbersMatrixIntermediate c t).pderivGt r (mk c t x a) (mk c t y b) ↔ t (pairTraceIdentity (c (dualInProof_5 r)) x y))
      fun c D B => ∀ x y, traceIdentity_5 D B (pairTraceIdentity (c (dualInProof_5 r)) x y) ↔ r (val D B x a) (val D B y b) := by
  have p : ∀ n i j, ValuationCondition fun e t => t (pairTraceIdentity n (canonicalHeights_9 e i) (canonicalHeights_9 e j)) := fun n i j => .pairTraceIdentity n (primrecGtCanonicalHeights i) (primrecGtCanonicalHeights j)
  have q : SubringLamCondition (U := ∀ s, AnalyticOnNhdBallMapsToKroneckerData s) (fun _ _ => True) fun c D B => ∀ x y, traceIdentity_5 D B (pairTraceIdentity (c (dualInProof_5 r)) x y) ↔ r (val D B x a) (val D B y b) :=
    (SubringLamCondition.sym _).mono (fun _ _ h => h) fun _ _ B h => traceIdentityIff h B
  refine (((q.depGt ((traceIdentityDualPair a).depGt (traceIdentityDualPair b))).axImpl
    (fun c => (p (dualPair c a) 0 1).instMaxInProof ((p (c (dualInProof_5 r)) 0 2).iff (p (c (dualInProof_5 r)) 1 2))) fun c D B h e k => ?_).axImpl
    (fun c => (p (dualPair c b) 0 1).instMaxInProof ((p (c (dualInProof_5 r)) 2 0).iff (p (c (dualInProof_5 r)) 2 1))) fun c D B h e k => ?_).mono
    (fun c t h x y => ?_) fun c D B h => h.1
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.1 _ _).1 k]) (h.1 _ _).symm)
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.2 _ _).1 k]) (h.1 _ _).symm)
  · have h1 := pairInProof_12 (A := fun x x' y => t (pairTraceIdentity (dualPair c a) x x') → (t (pairTraceIdentity (c (dualInProof_5 r)) x y) ↔ t (pairTraceIdentity (c (dualInProof_5 r)) x' y))) h.1.2
    have h2 := pairInProof_12 (A := fun y y' x => t (pairTraceIdentity (dualPair c b) y y') → (t (pairTraceIdentity (c (dualInProof_5 r)) x y) ↔ t (pairTraceIdentity (c (dualInProof_5 r)) x y'))) h.2
    exact iff_of_eq ((quotIdentity (fun x => t (pairTraceIdentity (c (dualInProof_5 r)) x (Quot.out (mk c t y b)))) (fun x x' k => propext (h1 x x' _ k)) x).trans
      (quotIdentity (fun y => t (pairTraceIdentity (c (dualInProof_5 r)) x y)) (fun y y' k => propext (h2 y y' x k)) y))

theorem dualPairTraceIdentity (s : σ) : SubringLamCondition (U := ∀ s, AnalyticOnNhdBallMapsToKroneckerData s) (fun c t => ∀ x y, mk c t x s = mk c t y s ↔ t (pairTraceIdentity (dualPair c s) x y))
    fun c D B => ∀ x y, traceIdentity_5 D B (pairTraceIdentity (dualPair c s) x y) ↔ val D B x s = val D B y s :=
  ((pderivGtIff fun x y : AnalyticOnNhdBallMapsToKroneckerData s => x = y).axImpl (fun c => ValuationCondition.pairTraceIdentity (dualPair c s) .id .id) fun _ _ _ h _ => (h _ _).2 rfl).mono
    (fun _ _ h x y => ⟨fun e => (h.1 x y).1 (by rw [e]; exact (h.1 y y).2 (h.2 y)), fun k => Quot.sound k⟩) fun _ _ _ h => h

theorem dualSym {s : σ} (a : AnalyticOnNhdBallMapsToKroneckerData s) : SubringLamCondition (U := ∀ s, AnalyticOnNhdBallMapsToKroneckerData s) (fun _ _ => True) fun c D B => val D B (matrixGtEval (c (dualInProof_2 fun _ => a)) 0) s = a :=
  (SubringLamCondition.sym _).mono (fun _ _ h => h) fun _ _ B h => canonicalHeightsIdentity_14 h B 0

theorem primrecIdentity_3 {Γ : List σ} {s : σ} {τ : ∀ M : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData, padicAlgCl M Γ → M.T s} (h : matrixInProof_24 Γ s τ) : ∃ f : (IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → ℕ) → ℕ → ℕ,
    (∀ c, Primrec (f c)) ∧ SubringLamCondition (fun c t => ∀ e, τ (AlgebraicNumbersMatrixIntermediate c t) (E1Impl c t Γ e) = mk c t (f c e) s)
      fun c D B => ∀ e, τ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (subalgebraInProof_4 D B Γ e) = val D B (f c e) s := by
  induction h with
  | hd Γ s => exact ⟨fun _ e => canonicalHeights_9 e 0, fun _ => primrecGtCanonicalHeights 0, .triv (fun _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  | tendstoGtCoeff s' _ ih =>
    obtain ⟨f, a, b⟩ := ih
    exact ⟨fun c e => f c e.unpair.2, fun c => (a c).comp primrecGtUnpair_7,
      b.mono (fun _ _ h e => h e.unpair.2) fun _ _ _ h e => h e.unpair.2⟩
  | addBound_2 Γ s a => exact ⟨fun c _ => matrixGtEval (c (dualInProof_2 fun _ => a)) 0, fun _ => .const _,
      (dualSym a).mono (fun _ _ _ _ => rfl) fun _ _ _ h _ => h.symm⟩
  | ap g _ _ ih ih' =>
    obtain ⟨f, a, b⟩ := ih
    obtain ⟨f', a', b'⟩ := ih'
    exact ⟨fun c e => pairDualPair (c (dualPair_2 g)) (f c e) (f' c e), fun c => primrecGt_10 _ (primrecGtPair_2 (a c) (a' c)),
      ((b.depGt b').depGt (dualPairIdentity g)).mono (fun c t h e => (congrArg₂ ((AlgebraicNumbersMatrixIntermediate c t).ap g) (h.1.1 e) (h.1.2 e)).trans (h.2 _ _))
        fun _ _ _ h e => (congrArg₂ g (h.1.1 e) (h.1.2 e)).trans (h.2 _ _).symm⟩

theorem valuationConditionIffTraceIdentity {Γ : List σ} {φ : ∀ M : AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData, padicAlgCl M Γ → Prop} (h : MatrixPderivGtNotAndCases Γ φ) : ∃ P : (IsSymmSubCondition (∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → ℕ) → ℕ → (ℕ → Prop) → Prop,
    (∀ c, ValuationCondition (P c)) ∧ SubringLamCondition (fun c t => ∀ e, φ (AlgebraicNumbersMatrixIntermediate c t) (E1Impl c t Γ e) ↔ P c e t)
      fun c D B => ∀ e, φ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (subalgebraInProof_4 D B Γ e) ↔ P c e (traceIdentity_5 D B) := by
  induction h with
  | @eq Γ s _ _ h h' =>
    obtain ⟨f, a, b⟩ := primrecIdentity_3 h
    obtain ⟨f', a', b'⟩ := primrecIdentity_3 h'
    exact ⟨fun c e t => t (pairTraceIdentity (dualPair c s) (f c e) (f' c e)), fun c => .pairTraceIdentity _ (a c) (a' c),
      ((b.depGt b').depGt (dualPairTraceIdentity s)).mono (fun c t h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | pderivGt r h h' =>
    obtain ⟨f, a, b⟩ := primrecIdentity_3 h
    obtain ⟨f', a', b'⟩ := primrecIdentity_3 h'
    exact ⟨fun c e t => t (pairTraceIdentity (c (dualInProof_5 r)) (f c e) (f' c e)), fun c => .pairTraceIdentity _ (a c) (a' c),
      ((b.depGt b').depGt (pderivGtIff r)).mono
        (fun c t h e => (iff_of_eq (congrArg₂ ((AlgebraicNumbersMatrixIntermediate c t).pderivGt r) (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ r (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | not _ ih =>
    obtain ⟨P, a, b⟩ := ih
    exact ⟨fun c e t => ¬ P c e t, fun c => (a c).negDotProduct, b.mono (fun _ _ h e => not_congr (h e)) fun _ _ _ h e => not_congr (h e)⟩
  | and _ _ ih ih' =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨P', a', b'⟩ := ih'
    exact ⟨fun c e t => P c e t ∧ P' c e t, fun c => (a c).depGt (a' c),
      (b.depGt b').mono (fun _ _ h e => and_congr (h.1 e) (h.2 e)) fun _ _ _ h e => and_congr (h.1 e) (h.2 e)⟩
  | @all Γ s φ _ ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨F, hF⟩ : ∃ F : (ℕ → ∀ s, AnalyticOnNhdBallMapsToKroneckerData s) → AnalyticOnNhdBallMapsToKroneckerData s, ∀ w, φ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (F w, powLeDist_2 (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) Γ w) → ∀ x : AnalyticOnNhdBallMapsToKroneckerData s, φ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (x, powLeDist_2 (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) Γ w) :=
      ⟨fun w => epsilon fun x : AnalyticOnNhdBallMapsToKroneckerData s => ¬ φ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (x, powLeDist_2 (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) Γ w), fun w h x => by_contra fun n =>
        epsilon_spec (p := fun x : AnalyticOnNhdBallMapsToKroneckerData s => ¬ φ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (x, powLeDist_2 (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) Γ w)) ⟨x, n⟩ h⟩
    have g : ∀ c, ValuationCondition fun e t => P c (Nat.pair (matrixGtEval (c (dualInProof_2 F)) e) e) t := fun c =>
      (a c).comp (Primrec₂.natPair.comp (primrecGt_10 _ .id) .id)
    have k : ∀ c D B, ((∀ e, φ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (subalgebraInProof_4 D B (s :: Γ) e) ↔ P c e (traceIdentity_5 D B)) ∧ D (c (dualInProof_2 F)) = dualInProof_2 F) →
        ∀ e, (∀ x : AnalyticOnNhdBallMapsToKroneckerData s, φ (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData) (x, subalgebraInProof_4 D B Γ e)) ↔ P c (Nat.pair (matrixGtEval (c (dualInProof_2 F)) e) e) (traceIdentity_5 D B) := fun c D B h e => by
      rw [← h.1, pairIdentity_14, canonicalHeightsIdentity_14 h.2]
      exact ⟨fun h => h _, hF _⟩
    refine ⟨_, g, ((b.depGt (SubringLamCondition.sym (dualInProof_2 F))).axImpl (fun c => ((g c).comp primrecGtUnpair_7).instMaxInProof (a c))
      fun c D B h e m => (h.1 e).1 ((k c D B h _).2 m _)).mono (fun c t h e => ⟨fun m => (h.1.1 _).1 ?_, fun m x => ?_⟩) k⟩
    · rw [pairIdentity_18]; exact m _
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x
      have := (h.1.1 _).2 (h.2 (Nat.pair x e) (by rw [Nat.unpair_pair]; exact m))
      rw [pairIdentity_18] at this
      exact this
end
end NatPairUnpairPairTheory.NatPairUnpairPairTheory_2

namespace NatPairUnpairPairTheory
open NatPairUnpairPairTheory_2
theorem depGt_2 : SubringPderivGtCondition_2 := by
  rintro σ AnalyticOnNhdBallMapsToKroneckerData _ n z sc lt supportLeLog ⟨φ, hφ, h0, H⟩
  obtain ⟨P, a, b⟩ := valuationConditionIffTraceIdentity hφ
  obtain ⟨c, D, A, g, h1, h2⟩ := ((b.depGt ((dualPairIdentity sc).depGt (dualSym z))).depGt ((pderivGtIff lt).depGt (pderivGtIff supportLeLog))).matrixAckMembership
  let nm : ℕ → ℕ := fun k => (fun x => pairDualPair (c (dualPair_2 sc)) x x)^[k] (matrixGtEval (c (dualInProof_2 fun _ => z)) 0)
  have existsIsUnitFactorial_2 : Primrec nm := Primrec.nat_iterate (h := fun (_ : ℕ) x => pairDualPair (c (dualPair_2 sc)) x x) .id (.const _)
    ((primrecGt_10 _ (primrecGtPair_2 .id .id)).comp .snd)
  obtain ⟨G, hG, h⟩ := (((g.comp primrecGtUnpair_7).depGt ((a c).comp (.const 0))).depGt ((ValuationCondition.pairTraceIdentity (c (dualInProof_5 lt)) (existsIsUnitFactorial_2.comp primrecGtUnpair_7) (.const 0)).depGt
    (ValuationCondition.pairTraceIdentity (c (dualInProof_5 supportLeLog)) (existsIsUnitFactorial_2.comp (primrecGtCanonicalHeights 0)) (.const 0)))).computableLePair fun k t => by
      by_contra hNeInProof
      simp only [not_exists, not_not, Nat.unpair_pair, canonicalHeightsEqX] at hNeInProof
      obtain ⟨⟨r1, r2, -⟩, addBound, zMod_4⟩ := h1 t fun e => (hNeInProof e).1.1
      have e : ∀ j, (AlgebraicNumbersMatrixIntermediate c t).ackBound z sc j = mk c t (nm j) n := fun j =>
        ((show Function.Semiconj (fun x => mk c t x n) (fun x => pairDualPair (c (dualPair_2 sc)) x x) fun x => (AlgebraicNumbersMatrixIntermediate c t).ap sc x x from
          fun x => (r2 x x).symm).iterate_right j _).symm
      refine H (AlgebraicNumbersMatrixIntermediate c t) ((r1 0).2 (hNeInProof 0).1.2) k (mk c t 0 n) (fun j => ?_) ?_
      · rw [e]; exact (addBound _ _).2 (hNeInProof j).2.1
      · rw [e]; exact (zMod_4 _ _).2 (hNeInProof 0).2.2
  refine ⟨G, hG, fun k B hB hb => ?_⟩
  obtain ⟨j, hj, hn⟩ := h k (traceIdentity_5 D (matrixEqAeval_2 B))
  obtain ⟨tendstoGtAtTop, ⟨r1, r2, hboundaryEq⟩, addBound, zMod_4⟩ := h2 (matrixEqAeval_2 B)
  have e : ∀ j, val D (matrixEqAeval_2 B) (nm j) n = (submoduleInProof_24 AnalyticOnNhdBallMapsToKroneckerData).ackBound z sc j := fun j =>
    ((show Function.Semiconj (fun x => val D (matrixEqAeval_2 B) x n) (fun x => pairDualPair (c (dualPair_2 sc)) x x) fun x => sc x x from
      fun x => r2 x x).iterate_right j _).trans (congrArg (fun x => sc x x)^[j] hboundaryEq)
  simp only [Nat.unpair_pair, canonicalHeightsEqX] at hn
  refine hn ⟨⟨tendstoGtAtTop j, (r1 0).1 h0⟩, (addBound _ _).2 ?_, (zMod_4 _ _).2 ?_⟩
  · rw [e, valueEqZero_2, aIdentity_152]; exact hB j hj
  · rw [e, valueEqZero_2, aIdentity_152]; exact hb
end NatPairUnpairPairTheory
