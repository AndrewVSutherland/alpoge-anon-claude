import P.EffectiveAbelianVarieties.RiemannForms.FlatMap

namespace ComputableAlgebraicNumbers

open Height Polynomial

section
variable {Ω : Type} [Field Ω]

def submoduleMatrix_2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

abbrev snocLast := IntermediateField ℚ AlgebraicNumbers

noncomputable abbrev DualCondition (k : snocLast) := submoduleMatrix_2 (k : Set AlgebraicNumbers)

def SubalgebraMatrixCondition {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgebraicNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

inductive VarNatNegPairCases
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : VarNatNegPairCases)
  | mul (a b : VarNatNegPairCases)
  | neg (a : VarNatNegPairCases)
  | inv (a : VarNatNegPairCases)

inductive BaseIntNotPairCases
  | eq (a b : VarNatNegPairCases)
  | base (a : VarNatNegPairCases)
  | int (a : VarNatNegPairCases)
  | not (φ : BaseIntNotPairCases)
  | and (φ ψ : BaseIntNotPairCases)
  | ex (φ : BaseIntNotPairCases)
  | supportEqAlgebraMap (l : List ℕ) (φ : BaseIntNotPairCases)

def VarNatNegPairCases.encodeBound_2 : VarNatNegPairCases → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.encodeBound_2 b.encodeBound_2)
  | mul a b => Nat.pair 3 (Nat.pair a.encodeBound_2 b.encodeBound_2)
  | neg a => Nat.pair 4 a.encodeBound_2
  | inv a => Nat.pair 5 a.encodeBound_2

def BaseIntNotPairCases.encodeBound_2 : BaseIntNotPairCases → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.encodeBound_2 b.encodeBound_2)
  | base a => Nat.pair 1 a.encodeBound_2
  | int a => Nat.pair 2 a.encodeBound_2
  | not φ => Nat.pair 3 φ.encodeBound_2
  | and φ ψ => Nat.pair 4 (Nat.pair φ.encodeBound_2 ψ.encodeBound_2)
  | ex φ => Nat.pair 5 φ.encodeBound_2
  | supportEqAlgebraMap l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.encodeBound_2)

def VarNatNegPairCases.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : VarNatNegPairCases → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def BaseIntNotPairCases.IsSaturatedImpl (p : ℕ) [Fact p.Prime] : BaseIntNotPairCases → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.IsSaturatedImpl p v
  | and φ ψ, v => φ.IsSaturatedImpl p v ∧ ψ.IsSaturatedImpl p v
  | ex φ, v => ∃ x, φ.IsSaturatedImpl p fun i => Nat.casesOn i x v
  | supportEqAlgebraMap l φ, v => φ.IsSaturatedImpl p fun i => v (l.getD i 0)

abbrev primeAlgebraicNumbers := ∀ (p : ℕ) [Fact p.Prime], AlgebraicNumbers →+* PadicAlgCl p

structure EffectiveFormImpl [Primcodable AlgebraicNumbers] (e : primeAlgebraicNumbers) : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b
  conj : ComputablePred fun x : List AlgebraicNumbers × List AlgebraicNumbers => ∃ g : RingAut AlgebraicNumbers, x.1.map g = x.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : BaseIntNotPairCases),
    φ.encodeBound_2 = x.1.2 ∧ φ.IsSaturatedImpl x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def ElimExpCondition (b : ℕ) : Set AlgebraicNumbers :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

noncomputable abbrev gen (α : AlgebraicNumbers) : snocLast := IntermediateField.adjoin ℚ {α}

instance (α : AlgebraicNumbers) : NumberField (gen α) where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral

def ComputableEncodeBoundCondition {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → BaseIntNotPairCases, Computable (fun a => (φ a).encodeBound_2) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).IsSaturatedImpl p v

end ComputableAlgebraicNumbers

namespace ComputableAlgebraicNumbers.affineHeightIdeal

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem matrixIdentity_54 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    computablePredGt_4 (r := fun (x : α × ℕ) b => r x.1 b) (computablePredGt hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class PrimcodableAlgebraicNumbersClass [Primcodable AlgebraicNumbers] : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b

variable [Primcodable AlgebraicNumbers]

theorem _root_.ComputableAlgebraicNumbers.EffectiveFormImpl.rootSubalgebraMatrix {e : primeAlgebraicNumbers} (he : EffectiveFormImpl e) : PrimcodableAlgebraicNumbersClass := ⟨he.add, he.mul⟩

variable [PrimcodableAlgebraicNumbersClass] {f g : α → AlgebraicNumbers}

@[fun_prop] theorem computableGtAdd_2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  PrimcodableAlgebraicNumbersClass.add.comp hf hg

@[fun_prop] theorem computableGtMul_2 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  PrimcodableAlgebraicNumbersClass.mul.comp hf hg

@[fun_prop] theorem computableGt_50 (hf : Computable f) : Computable fun a => -f a :=
  (computableGtMul_2 (const (-1)) hf).of_eq fun _ => by simp

@[fun_prop] theorem computableGtSub_4 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (computableGtAdd_2 hf (computableGt_50 hg)).of_eq fun _ => by ring

@[fun_prop] theorem computableGt_4 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := matrixIdentity_54 (r := fun a b : AlgebraicNumbers => a * b = 1 ∨ a = 0 ∧ b = 0)
    (computablePredGt_5 (computablePredIdentity (by fun_prop) (by fun_prop))
      (computablePredGt_2 (computablePredIdentity (by fun_prop) (by fun_prop)) (computablePredIdentity (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computableGt_102 (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a :=
  (computableGtMul_2 hf (computableGt_4 hg)).of_eq fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem computableGtPow_6 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem computableGtAlgebraicNumbers_2 {n : α → ℕ} (hn : Computable n) : Computable fun a => (n a : AlgebraicNumbers) :=
  (iterate (h := fun _ (x : AlgebraicNumbers) => 1 + x) (by fun_prop) hn (const 0)).of_eq fun a => by simp

@[fun_prop] theorem computableGtAlgebraicNumbers {n : α → ℤ} (hn : Computable n) : Computable fun a => (n a : AlgebraicNumbers) :=
  (computableGtSub_4 (computableGtAlgebraicNumbers_2 (computableGtToNat hn)) (computableGtAlgebraicNumbers_2 (computableGtToNat (computableGt_15 hn)))).of_eq fun a => by
    have := congrArg (Int.cast : ℤ → AlgebraicNumbers) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

@[fun_prop] theorem computableGtSum_3 {l : α → List AlgebraicNumbers} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

@[fun_prop] theorem computableGtProd {l : α → List AlgebraicNumbers} (hl : Computable l) : Computable fun a => (l a).prod :=
  (foldr hl (h := fun _ b s => b * s) (s := fun _ => 1) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

open Classical in
noncomputable def submoduleFrame_4 (logDetEqMax ws : List AlgebraicNumbers) (z : AlgebraicNumbers) : AlgebraicNumbers := ws.getD (logDetEqMax.idxOf z) 0

omit [PrimcodableAlgebraicNumbersClass] in
@[fun_prop] theorem computableGtSubmoduleFrame {logDetEqMax ws : α → List AlgebraicNumbers} (hz : Computable logDetEqMax) (hw : Computable ws)
    (hf : Computable f) : Computable fun a => submoduleFrame_4 (logDetEqMax a) (ws a) (f a) := by
  classical
  exact computableGtGetD hw (by convert computableGtIdxOf hz hf) (const 0)

omit [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] in
theorem submoduleFrameIdentity {logDetEqMax : List AlgebraicNumbers} (σ : AlgebraicNumbers → AlgebraicNumbers) {z : AlgebraicNumbers} (h : z ∈ logDetEqMax) :
    submoduleFrame_4 logDetEqMax (logDetEqMax.map σ) z = σ z := by
  classical
  have := List.idxOf_lt_length_iff.2 h
  unfold submoduleFrame_4
  rw [List.getD_eq_getElem _ _ (by simpa using this)]
  simp

omit [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] in
theorem algebraicNumbersIdentity_3 {p : ℕ} [Fact p.Prime] (e e' : AlgebraicNumbers →+* PadicAlgCl p) :
    ∃ σ : RingAut AlgebraicNumbers, e' = e.comp (σ : AlgebraicNumbers →+* AlgebraicNumbers) := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let _ : Algebra AlgebraicNumbers (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' AlgebraicNumbers).toRingEquiv, RingHom.ext fun z =>
    (φ.restrictNormal_commutes AlgebraicNumbers z).symm⟩

omit [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] in
theorem genIff_2 {α : AlgebraicNumbers} {g : RingAut AlgebraicNumbers} : g ∈ DualCondition (gen α) ↔ g α = α := by
  refine ⟨fun h => h α (IntermediateField.mem_adjoin_simple_self ℚ α), fun h z hz => ?_⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] in
theorem subalgebraMatrixSubset {a b : ℕ} (h : a ≤ b) : ElimExpCondition a ⊆ ElimExpCondition b :=
  fun _ ⟨g, h0, h1, h2, h3⟩ => ⟨g, h0, h1.trans h, fun i => (h2 i).trans h, h3⟩

omit [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] in
theorem polynomialHomEvalMem {b : ℕ} {z : AlgebraicNumbers} (σ : RingAut AlgebraicNumbers) (h : z ∈ ElimExpCondition b) : σ z ∈ ElimExpCondition b := by
  obtain ⟨g, h0, h1, h2, h3⟩ := h
  refine ⟨g, h0, h1, h2, ?_⟩
  have := Polynomial.hom_eval₂ g (algebraMap ℤ AlgebraicNumbers) (σ : AlgebraicNumbers →+* AlgebraicNumbers) z
  rw [← Polynomial.aeval_def, h3, map_zero, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ AlgebraicNumbers)]
    at this
  exact this.symm

omit [Primcodable AlgebraicNumbers] [PrimcodableAlgebraicNumbersClass] in
theorem minpolyLeB {b p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) {z : AlgebraicNumbers}
    (h : z ∈ ElimExpCondition b) : (minpoly ℚ_[p] (e z)).natDegree ≤ b := by
  obtain ⟨g, h0, h1, -, h3⟩ := h
  have h4 : g.map (algebraMap ℤ ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ_[p]).injective_int).2 h0
  have h5 : Polynomial.aeval (e z) (g.map (algebraMap ℤ ℚ_[p])) = 0 := by
    have := Polynomial.hom_eval₂ g (algebraMap ℤ AlgebraicNumbers) e z
    rw [← Polynomial.aeval_def, h3, map_zero] at this
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, this]
    congr 1
    exact RingHom.ext_int _ _
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h5) h4).trans
    (Polynomial.natDegree_map_le.trans h1)

end ComputableAlgebraicNumbers.affineHeightIdeal

namespace ComputableAlgebraicNumbers

def ComputablePredPrimeCondition : Prop :=
  ComputablePred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : BaseIntNotPairCases),
    φ.encodeBound_2 = x.2 ∧ φ.IsSaturatedImpl x.1 fun _ => 0

def ComputablePredAlgebraicNumbers [Primcodable AlgebraicNumbers] : Prop :=
  ComputablePred fun x : List AlgebraicNumbers × List AlgebraicNumbers => ∃ g : RingAut AlgebraicNumbers, x.1.map g = x.2

def ComputablePredAlgebraicNumbers_2 [Primcodable AlgebraicNumbers] (e : primeAlgebraicNumbers) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : BaseIntNotPairCases),
    φ.encodeBound_2 = x.1.2 ∧ φ.IsSaturatedImpl x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def ComputablePredAlgebraicNumbers_3 [Primcodable AlgebraicNumbers] (e : primeAlgebraicNumbers) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut AlgebraicNumbers), SubalgebraMatrixCondition (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2

end ComputableAlgebraicNumbers

namespace ComputableAlgebraicNumbers

open Polynomial

def BaseIntNotPairCases.ValuationConditionConjCondition {Ω : Type} [Field Ω] (P O : Set Ω) : BaseIntNotPairCases → (ℕ → Ω) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => a.eval v ∈ P
  | int a, v => a.eval v ∈ O
  | not φ, v => ¬ φ.ValuationConditionConjCondition P O v
  | and φ ψ, v => φ.ValuationConditionConjCondition P O v ∧ ψ.ValuationConditionConjCondition P O v
  | ex φ, v => ∃ x, φ.ValuationConditionConjCondition P O fun i => Nat.casesOn i x v
  | supportEqAlgebraMap l φ, v => φ.ValuationConditionConjCondition P O fun i => v (l.getD i 0)

section
variable {K K' : Type} [Field K] [Field K']

structure ValuationSubringCharCharZeroData (p : ℕ) (O : ValuationSubring K) : Prop where
  char : CharZero K
  proper : (p : K)⁻¹ ∉ O
  residue : ∀ x ∈ O, ∃ a : ℕ, a < p ∧ ∃ y ∈ O, x = (a : K) + p * y
  group : ∀ n : ℕ, ∀ x : K, ∃ i ≤ n, ∃ y : K,
    O.valuation x = O.valuation ((p : K) ^ i * y ^ (n + 1))
  root : ∀ f : K[X], (∀ i, f.coeff i ∈ O) → O.valuation (f.coeff 0) < 1 →
    O.valuation (f.coeff 1) = 1 → ∃ b, O.valuation b < 1 ∧ f.eval b = 0

def ValuationEvalCondition (O : ValuationSubring K) : Prop :=
  ∀ (g h : ℕ → K[X]) (n : ℕ → ℕ) (c : ℕ → K),
    (∀ m, ∃ x, ∀ i < m, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) →
    ∃ x, ∀ i, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x

structure ValuationSubringIntComputablePred (O : ValuationSubring K) (O' : ValuationSubring K') {k : Type} [Field k]
    (f : k →+* K) (f' : k →+* K') : Prop where
  int : ∀ x, f x ∈ O ↔ f' x ∈ O'
  pow : ∀ (n : ℕ) x, (∃ y, y ^ n = f x) ↔ ∃ y, y ^ n = f' x

end

variable {Ω : Type} [Field Ω]

def IdealMvPolynomialCutMoveData (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ ValuationSubringCharCharZeroData p O'

def ExpVectorCondition (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ ValuationSubringCharCharZeroData p O' ∧ ValuationEvalCondition O' ∧
      ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x

end ComputableAlgebraicNumbers

namespace ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory

open affineHeightIdeal

macro "pairInProof_28" : tactic => `(tactic| repeat' first
  | (with_reducible show Computable _); fun_prop
  | with_reducible first
    | assumption
    | refine computablePredGt_2 ?_ ?_ | refine computablePredGt_5 ?_ ?_ | refine computablePredIff ?_ ?_ | refine computablePredGt_3 ?_ ?_
    | refine computablePredGt_4 ?_ ?_ | refine ComputablePred.not ?_ | refine computablePredInProof ?_ ?_ | refine evalMembership ?_ ?_
    | refine idealBound ?_ ?_ | refine prodIff ?_ ?_ | refine powerSeriesIff ?_ ?_ | refine computablePredGt_8 ?_ ?_
    | refine computablePredGtPrime_2 ?_ | refine computablePredIdentity ?_ ?_ | refine computablePredGt_6 fun _ => ?_)

end ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory
