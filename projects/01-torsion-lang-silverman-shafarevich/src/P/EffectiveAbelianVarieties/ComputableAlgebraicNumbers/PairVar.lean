import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsSaturated

namespace ComputableAlgebraicNumbers.ToReREPredTheory

open affineHeightIdeal OptionToListOptionSomeIffTheory

abbrev padicAlgCl := List ℕ × ℕ
abbrev U := ℕ × padicAlgCl

def analyticAtIdentity (b t : ℕ) (e : padicAlgCl) : ℕ :=
  Nat.pair (Nat.pair b t) (Nat.pair (Encodable.encode e.1) e.2) + 1

def A (a b : ℕ) : ℕ := analyticAtIdentity 0 (VarNatNegPairCases.add (.var 0) (.var 1)).encodeBound_2 ([a, b], 0)
def M (a b : ℕ) : ℕ := analyticAtIdentity 0 (VarNatNegPairCases.mul (.var 0) (.var 1)).encodeBound_2 ([a, b], 0)
def N (a : ℕ) : ℕ := analyticAtIdentity 0 (VarNatNegPairCases.neg (.var 0)).encodeBound_2 ([a], 0)
def I (a : ℕ) : ℕ := analyticAtIdentity 0 (VarNatNegPairCases.inv (.var 0)).encodeBound_2 ([a], 0)
def Z : ℕ := analyticAtIdentity 0 (VarNatNegPairCases.nat 0).encodeBound_2 ([], 0)
def E : ℕ := analyticAtIdentity 0 (VarNatNegPairCases.nat 1).encodeBound_2 ([], 0)
def Q (a b : ℕ) : U := ((BaseIntNotPairCases.eq (.var 0) (.var 1)).encodeBound_2, [a, b], 0)
def baseVarInProof (a : ℕ) : U := ((BaseIntNotPairCases.base (.var 0)).encodeBound_2, [a], 0)
def intVar (a : ℕ) : U := ((BaseIntNotPairCases.int (.var 0)).encodeBound_2, [a], 0)
def pairInProof_20 (i : ℕ) : ℕ := Nat.pair 0 i
def pairInProof_21 (i : ℕ) : ℕ := Nat.pair 1 i

def baseVarIntVar (x y z w : ℕ) : List (List U × List U) :=
  [([], [Q x x]),
    ([Q x y], [Q y x]),
    ([Q x y, Q y z], [Q x z]),
    ([Q x y, Q z w], [Q (A x z) (A y w)]),
    ([Q x y, Q z w], [Q (M x z) (M y w)]),
    ([Q x y], [Q (N x) (N y)]),
    ([Q x y], [Q (I x) (I y)]),
    ([Q x y, baseVarInProof x], [baseVarInProof y]),
    ([Q x y, intVar x], [intVar y]),
    ([], [Q (A (A x y) z) (A x (A y z))]),
    ([], [Q (A Z x) x]),
    ([], [Q (A (N x) x) Z]),
    ([], [Q (M (M x y) z) (M x (M y z))]),
    ([], [Q (M x y) (M y x)]),
    ([], [Q (M E x) x]),
    ([], [Q x Z, Q (M x (I x)) E]),
    ([], [Q (I Z) Z]),
    ([], [Q (M x (A y z)) (A (M x y) (M x z))]),
    ([Q Z E], [])]

def pairGetD (s t x : ℕ) (e : padicAlgCl) : List (List U × List U) :=
  [([], [Q (analyticAtIdentity 0 (pairInProof_20 x) e) (e.1.getD x e.2)]),
    ([], [Q (analyticAtIdentity 0 (pairInProof_21 0) e) Z]),
    ([], [Q (analyticAtIdentity 0 (pairInProof_21 (x + 1)) e) (A (analyticAtIdentity 0 (pairInProof_21 x) e) E)]),
    ([], [Q (analyticAtIdentity 0 (Nat.pair 2 (Nat.pair s t)) e) (A (analyticAtIdentity 0 s e) (analyticAtIdentity 0 t e))]),
    ([], [Q (analyticAtIdentity 0 (Nat.pair 3 (Nat.pair s t)) e) (M (analyticAtIdentity 0 s e) (analyticAtIdentity 0 t e))]),
    ([], [Q (analyticAtIdentity 0 (Nat.pair 4 s) e) (N (analyticAtIdentity 0 s e))]),
    ([], [Q (analyticAtIdentity 0 (Nat.pair 5 s) e) (I (analyticAtIdentity 0 s e))]),
    ([(Nat.pair 0 (Nat.pair s t), e)], [Q (analyticAtIdentity 0 s e) (analyticAtIdentity 0 t e)]),
    ([Q (analyticAtIdentity 0 s e) (analyticAtIdentity 0 t e)], [(Nat.pair 0 (Nat.pair s t), e)]),
    ([(Nat.pair 1 s, e)], [baseVarInProof (analyticAtIdentity 0 s e)]),
    ([baseVarInProof (analyticAtIdentity 0 s e)], [(Nat.pair 1 s, e)]),
    ([(Nat.pair 2 s, e)], [intVar (analyticAtIdentity 0 s e)]),
    ([intVar (analyticAtIdentity 0 s e)], [(Nat.pair 2 s, e)])]

def pairInProof_7 (φ ψ x : ℕ) (l : List ℕ) (e : padicAlgCl) : List (List U × List U) :=
  [([(Nat.pair 3 φ, e), (φ, e)], []),
    ([], [(φ, e), (Nat.pair 3 φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(ψ, e)]),
    ([(φ, e), (ψ, e)], [(Nat.pair 4 (Nat.pair φ ψ), e)]),
    ([(φ, x :: e.1, e.2)], [(Nat.pair 5 φ, e)]),
    ([(Nat.pair 5 φ, e)], [(φ, analyticAtIdentity 1 φ e :: e.1, e.2)]),
    ([(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)],
      [(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)]),
    ([(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)],
      [(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)])]

section
variable {α : Type} [Primcodable α] {f g k : α → ℕ} {e : α → padicAlgCl}

@[fun_prop] theorem computableGt_293 (hf : Computable f) (hg : Computable g) (he : Computable e) :
    Computable fun a => analyticAtIdentity (f a) (g a) (e a) := by unfold analyticAtIdentity; fun_prop
@[fun_prop] theorem computableGt_222 (hf : Computable f) (hg : Computable g) :
    Computable fun a => A (f a) (g a) := by unfold A; fun_prop
@[fun_prop] theorem computableGt_151 (hf : Computable f) (hg : Computable g) :
    Computable fun a => M (f a) (g a) := by unfold M; fun_prop
@[fun_prop] theorem computableGt_116 (hf : Computable f) (hg : Computable g) :
    Computable fun a => Q (f a) (g a) := by unfold Q; fun_prop
@[fun_prop] theorem computableGt_238 (hf : Computable f) : Computable fun a => N (f a) := by
  unfold N; fun_prop
@[fun_prop] theorem computableGt_275 (hf : Computable f) : Computable fun a => I (f a) := by
  unfold I; fun_prop
@[fun_prop] theorem computableGtBaseVar (hf : Computable f) : Computable fun a => baseVarInProof (f a) := by
  unfold baseVarInProof; fun_prop
@[fun_prop] theorem computableGtIntVar (hf : Computable f) : Computable fun a => intVar (f a) := by
  unfold intVar; fun_prop
@[fun_prop] theorem computableGtPair_4 (hf : Computable f) : Computable fun a => pairInProof_20 (f a) := by
  unfold pairInProof_20; fun_prop
@[fun_prop] theorem computableGtPair_5 (hf : Computable f) : Computable fun a => pairInProof_21 (f a) := by
  unfold pairInProof_21; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computableGt_187 {r : α → ℕ} (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (hr : Computable r) : Computable fun a => baseVarIntVar (f a) (g a) (k a) (r a) := by
  unfold baseVarIntVar; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computableGt_246 (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (he : Computable e) : Computable fun a => pairGetD (f a) (g a) (k a) (e a) := by
  unfold pairGetD; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computableGtPair_6 {l : α → List ℕ} (hf : Computable f) (hg : Computable g)
    (hk : Computable k) (hl : Computable l) (he : Computable e) :
    Computable fun a => pairInProof_7 (f a) (g a) (k a) (l a) (e a) := by
  unfold pairInProof_7; fun_prop (config := { maxSteps := 1000000 })

end

def submoduleResidueField (axImpl : ℕ → ℕ) (c : ℕ) (k : List U × List U) : Prop :=
  (∃ y : ℕ × ℕ × ℕ × ℕ, k ∈ baseVarIntVar y.1 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × padicAlgCl, (∃ s : VarNatNegPairCases, s.encodeBound_2 = y.1.1) ∧ (∃ t : VarNatNegPairCases, t.encodeBound_2 = y.1.2) ∧
    k ∈ pairGetD y.1.1 y.1.2 y.2.1 y.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × List ℕ × padicAlgCl, (∃ s : BaseIntNotPairCases, s.encodeBound_2 = y.1.1) ∧ (∃ t : BaseIntNotPairCases, t.encodeBound_2 = y.1.2) ∧
    k ∈ pairInProof_7 y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : ℕ × padicAlgCl, k = ([], [(axImpl y.1, y.2)])) ∨ k = ([(c, [], Z)], [])

theorem rEPredGt_8 {axImpl : ℕ × ℕ → ℕ} (h : Computable axImpl) :
    REPred fun x : (ℕ × ℕ) × List U × List U => submoduleResidueField (fun n => axImpl (x.1.1, n)) x.1.2 x.2 := by
  refine rEPredGt_2 (rEPredGt_3 (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × ℕ × ℕ × ℕ =>
      z.1.2 ∈ baseVarIntVar z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by pairInProof_28))
    (rEPredGt_2 (rEPredGt_3 (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × padicAlgCl =>
      (∃ s : VarNatNegPairCases, s.encodeBound_2 = z.2.1.1) ∧ (∃ t : VarNatNegPairCases, t.encodeBound_2 = z.2.1.2) ∧
        z.1.2 ∈ pairGetD z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
      (computablePredGt_2 (computablePredGt computablePredEqC_2 (by fun_prop)) (computablePredGt_2 (computablePredGt computablePredEqC_2 (by fun_prop)) (by pairInProof_28))))
    (rEPredGt_2 (rEPredGt_3 (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × List ℕ × padicAlgCl =>
      (∃ s : BaseIntNotPairCases, s.encodeBound_2 = z.2.1.1) ∧ (∃ t : BaseIntNotPairCases, t.encodeBound_2 = z.2.1.2) ∧
        z.1.2 ∈ pairInProof_7 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (computablePredGt_2 (computablePredGt computablePredEqC (by fun_prop)) (computablePredGt_2 (computablePredGt computablePredEqC (by fun_prop)) (by pairInProof_28))))
    (rEPredGt_2 (rEPredGt_3 (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × padicAlgCl =>
      z.1.2 = ([], [(axImpl (z.1.1.1, z.2.1), z.2.2)])) (by pairInProof_28))
      (ComputablePred.to_re (by pairInProof_28)))))

theorem closedIffMvPolynomial {τ : U → Prop} {axImpl : ℕ → ℕ} {c : ℕ} : (∀ k, submoduleResidueField axImpl c k → IsSaturatedImpl τ k) ↔
    (∀ x y z w, ∀ k ∈ baseVarIntVar x y z w, IsSaturatedImpl τ k) ∧
    (∀ (s t : VarNatNegPairCases) x e, ∀ k ∈ pairGetD s.encodeBound_2 t.encodeBound_2 x e, IsSaturatedImpl τ k) ∧
    (∀ (φ ψ : BaseIntNotPairCases) x l e, ∀ k ∈ pairInProof_7 φ.encodeBound_2 ψ.encodeBound_2 x l e, IsSaturatedImpl τ k) ∧
    (∀ n e, τ (axImpl n, e)) ∧ ¬ τ (c, [], Z) := by
  constructor
  · intro h
    refine ⟨fun x y z w k hk => h k (.inl ⟨(x, y, z, w), hk⟩),
      fun s t x e k hk => h k (.inr (.inl ⟨((_, _), x, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩)),
      fun s t x l e k hk => h k (.inr (.inr (.inl ⟨((_, _), x, l, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩))),
      fun n e => ?_, ?_⟩
    · simpa [IsSaturatedImpl] using h _ (.inr (.inr (.inr (.inl ⟨(n, e), rfl⟩))))
    · simpa [IsSaturatedImpl] using h _ (.inr (.inr (.inr (.inr rfl))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ k (⟨y, h⟩ | ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ |
      ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ | ⟨y, rfl⟩ | rfl)
    · exact h1 _ _ _ _ k h
    · exact h2 _ _ _ _ k h
    · exact h3 _ _ _ _ _ k h
    · simpa [IsSaturatedImpl] using h4 _ _
    · simpa [IsSaturatedImpl] using h5

section
variable (s t : VarNatNegPairCases) (φ ψ : BaseIntNotPairCases) (i : ℕ) (l : List ℕ)
theorem mvPolynomialInProof : pairInProof_20 i = (VarNatNegPairCases.var i).encodeBound_2 := rfl
theorem k1Impl : pairInProof_21 i = (VarNatNegPairCases.nat i).encodeBound_2 := rfl
theorem k2Impl : Nat.pair 2 (Nat.pair s.encodeBound_2 t.encodeBound_2) = (VarNatNegPairCases.add s t).encodeBound_2 := rfl
theorem k3 : Nat.pair 3 (Nat.pair s.encodeBound_2 t.encodeBound_2) = (VarNatNegPairCases.mul s t).encodeBound_2 := rfl
theorem k4 : Nat.pair 4 s.encodeBound_2 = (VarNatNegPairCases.neg s).encodeBound_2 := rfl
theorem k5 : Nat.pair 5 s.encodeBound_2 = (VarNatNegPairCases.inv s).encodeBound_2 := rfl
theorem pairIdentity : Nat.pair 0 (Nat.pair s.encodeBound_2 t.encodeBound_2) = (BaseIntNotPairCases.eq s t).encodeBound_2 := rfl
theorem pairEqBase : Nat.pair 1 s.encodeBound_2 = (BaseIntNotPairCases.base s).encodeBound_2 := rfl
theorem pairEqInt : Nat.pair 2 s.encodeBound_2 = (BaseIntNotPairCases.int s).encodeBound_2 := rfl
theorem f3Impl : Nat.pair 3 φ.encodeBound_2 = φ.not.encodeBound_2 := rfl
theorem f4 : Nat.pair 4 (Nat.pair φ.encodeBound_2 ψ.encodeBound_2) = (φ.and ψ).encodeBound_2 := rfl
theorem f5 : Nat.pair 5 φ.encodeBound_2 = φ.ex.encodeBound_2 := rfl
theorem pairIdentity_2 : Nat.pair 6 (Nat.pair (Encodable.encode l) φ.encodeBound_2) = (φ.supportEqAlgebraMap l).encodeBound_2 := rfl
end

theorem iffIsSaturated {τ : U → Prop} {u : U} {n p : List U} :
    IsSaturatedImpl τ (u :: n, p) ↔ (τ u → IsSaturatedImpl τ (n, p)) := by simp [IsSaturatedImpl]

theorem isSaturatedIffFalse {τ : U → Prop} : IsSaturatedImpl τ ([], []) ↔ False := by simp [IsSaturatedImpl]

theorem isSaturatedIff_2 {τ : U → Prop} {u : U} : IsSaturatedImpl τ ([], [u]) ↔ τ u := by simp [IsSaturatedImpl]

theorem iffIsSaturated_2 {τ : U → Prop} {u v : U} : IsSaturatedImpl τ ([], [u, v]) ↔ (¬ τ u → τ v) := by
  rw [← or_iff_not_imp_left]
  simp [IsSaturatedImpl]

def powLeDist_2 {Ω : Type} (ι : ℕ → Ω) (e : padicAlgCl) (i : ℕ) : Ω := ι (e.1.getD i e.2)

theorem casesOnIdentity_2 {Ω : Type} (ι : ℕ → Ω) (x : ℕ) (e : padicAlgCl) :
    powLeDist_2 ι (x :: e.1, e.2) = fun i => Nat.casesOn i (ι x) (powLeDist_2 ι e) := by
  funext i
  cases i <;> rfl

theorem getDIdentity {Ω : Type} (ι : ℕ → Ω) (l : List ℕ) (e : padicAlgCl) :
    powLeDist_2 ι (l.map (e.1.getD · e.2), e.1.getD 0 e.2) = fun i => powLeDist_2 ι e (l.getD i 0) := by
  funext i
  exact congrArg ι (List.getD_map l 0 (e.1.getD · e.2))

end ComputableAlgebraicNumbers.ToReREPredTheory
